/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal

set_option linter.privateModule false

/-!
# Sloppy CCA and salted Fujisaki-Okamoto correctness tests
-/

/-! Clients of the sloppy-CCA API ([BonehShoup2023], Exercise 12.2, p. 512): the plaintext scheme
over `Bool`, whose ciphertext of `b` is `[b]`, turned sloppy; and one failing case for each
hypothesis of `Encryption.not_indcca2On_sloppy`. -/

section

namespace CslibFrontierTests.Crypto.SloppyCCA

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

/-- Key generation of the plaintext scheme: empty keys. -/
noncomputable def plainKeyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])

/-- Encryption of the plaintext scheme: the ciphertext of `b` is `[b]`. -/
noncomputable def plainEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

/-- Decryption of the plaintext scheme: the first ciphertext bit. -/
def plainDecrypt : ℕ → List Bool → List Bool → Option Bool := fun _ _ ct => ct.head?

theorem plain_correct (n : ℕ) :
    (PKE.mk (plainKeyGen n) (plainEncrypt n) (plainDecrypt n)).Correct := by
  intro keys _ m c hc
  simp only [plainEncrypt, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
  simp [hc, plainDecrypt]

/-! ### The attack -/

-- The sloppy plaintext scheme is again correct.
example (n : ℕ) : (PKE.mk (plainKeyGen n) (sloppyEncrypt plainEncrypt n)
    (sloppyDecrypt plainDecrypt n)).Correct :=
  sloppy_correct (plain_correct n)

-- The adversary with challenge pair `(false, true)` is strict oracle PPT.
example : (sloppyAdversary encBool (fun _ _ => false) (fun _ _ => true)).IsPPT encBool :=
  isPPT_sloppyAdversary (.const false) (.const true)

-- It has advantage exactly `1` at every parameter.
example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool plainKeyGen
        (sloppyEncrypt plainEncrypt) (sloppyDecrypt plainDecrypt)
        (sloppyAdversary encBool (fun _ _ => false) (fun _ _ => true)) false n))
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool plainKeyGen
        (sloppyEncrypt plainEncrypt) (sloppyDecrypt plainDecrypt)
        (sloppyAdversary encBool (fun _ _ => false) (fun _ _ => true)) true n)) = 1 :=
  advantage_cca2GameOn_sloppyAdversary (plain_correct n) (fun _ _ => rfl)
    fun _ _ => Bool.false_ne_true

-- So the sloppy plaintext scheme is not 1CCA secure.
example : ¬ INDCCA2On (fun _ _ _ _ => true) encBool encBool plainKeyGen
    (sloppyEncrypt plainEncrypt) (sloppyDecrypt plainDecrypt) :=
  not_indcca2On_sloppy (msg₀ := fun _ _ => false) (msg₁ := fun _ _ => true) (.const false)
    (.const true) plain_correct (fun _ _ _ => rfl) fun _ _ _ => Bool.false_ne_true

-- The transformation changes every sloppy ciphertext but not its decryption, for any decryptor:
-- this is why `eval_cca2GameOn_maulAdversary` asks only that the ciphertext change.
example {Out : Type} (decrypt : ℕ → List Bool → List Bool → Option Out) (n : ℕ)
    (sk c : List Bool) :
    (c ++ [false]).dropLast ++ [true] ≠ c ++ [false] ∧
      sloppyDecrypt decrypt n sk ((c ++ [false]).dropLast ++ [true]) =
        sloppyDecrypt decrypt n sk (c ++ [false]) := by
  simp

/-! ### Each hypothesis is needed

When encryption has the same law on every admissible pair, the two worlds of the 1CCA game have the
same law, so the scheme is `INDCCA2On`. Each example below drops one hypothesis of
`not_indcca2On_sloppy` and keeps the others. -/

/-- If encryption has the same law on both messages of every admissible pair, every scheme is
`INDCCA2On`. -/
theorem indcca2On_of_eval_encrypt_eq {Msg Out : Type} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      ProbComp.eval (encrypt n pk m₀) = ProbComp.eval (encrypt n pk m₁)) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := by
  have hgame : ∀ adversary n,
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n) =
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n) := by
    intro adversary n
    simp only [cca2GameOn, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun choiceOut => ?_))
    by_cases hv : valid n keys.1 choiceOut.1.msg₀ choiceOut.1.msg₁ = true
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, h n _ _ _ hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  unfold INDCCA2On
  simp only [hgame]
  exact Game.Indistinguishable.refl _ _

-- `hvalid` is needed: when no pair is admissible, every sloppy scheme is `INDCCA2On`.
example {Msg : Type} {encMsg : Msg ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg} :
    INDCCA2On (fun _ _ _ _ => false) encMsg encMsg keyGen (sloppyEncrypt encrypt)
      (sloppyDecrypt decrypt) :=
  indcca2On_of_eval_encrypt_eq fun _ _ _ _ h => absurd h Bool.false_ne_true

-- `hne` is needed: over a one-element message type, every sloppy scheme is `INDCCA2On`.
example {encMsg : Unit ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Unit → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Unit} :
    INDCCA2On (fun _ _ _ _ => true) encMsg encMsg keyGen (sloppyEncrypt encrypt)
      (sloppyDecrypt decrypt) :=
  indcca2On_of_eval_encrypt_eq fun _ _ m₀ m₁ _ => by rw [Subsingleton.elim m₀ m₁]

-- `hcorrect` is needed: the scheme with the empty ciphertext and a rejecting decryptor, which is
-- not correct, turns into a sloppy scheme that is `INDCCA2On`, although `(false, true)` is a
-- polynomial-time, distinct, admissible pair.
example : INDCCA2On (fun _ _ _ _ => true) encBool encBool plainKeyGen
    (sloppyEncrypt fun _ _ (_ : Bool) => pure [])
    (sloppyDecrypt fun _ _ _ => (none : Option Bool)) :=
  indcca2On_of_eval_encrypt_eq fun _ _ _ _ _ => by simp only [eval_sloppyEncrypt]

end CslibFrontierTests.Crypto.SloppyCCA

end

/-!
## Tests for the salted joint-oracle FO correctness hop

The fixtures below keep the direct joint-oracle witness and the decapsulation-only witness
separate. Their exact query bounds detect counting the two projections of a joint reply twice or
dropping the `qD` contribution. The connected explicit-coin PKE has one good and one bad Boolean
coin for every message, so both local bad-event probabilities and its global correctness error are
exactly `1 / 2` rather than vacuous endpoints. Distinct key and coin types make projection order a
type-level regression. A Bool-prefix execution regression checks that an off-target joint query
leaves `LD` unchanged and has an independent key from a subsequent target query. Randomized
challenge-aware clients check the coupled `(qRO + qD + 1) * δ` bound, probability-`1`
`G`-consistency of challenge encapsulation over nontrivial keys, and exact `9 / 32` tightness
witnessing the necessity of the `+ 1` challenge-query term.
-/
namespace CslibFrontierTests.SaltedFOCorrectness

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Cslib.Probability
open scoped ENNReal

/-- Boolean explicit-coin PKE with failure exactly when the sampled coin is `true`. -/
noncomputable def halfErrorPKE : ExplicitCoinPKE Unit Unit Bool Bool Bool where
  keyGen := pure ((), ())
  sampleCoins := ProbComp.uniform Bool
  encDet _ message coins := message ^^ coins
  dec _ ciphertext := some ciphertext

/-- Each message has one failing coin among the two uniform Boolean coins. -/
theorem halfErrorPKE_msgFailProb (message : Bool) :
    halfErrorPKE.msgFailProb () () message = 1 / 2 := by
  cases message <;>
    simp [ExplicitCoinPKE.msgFailProb, halfErrorPKE, Set.indicator,
      PMF.uniformOfFintype_apply, Fintype.card_bool]

theorem halfErrorPKE_keyPairMaxFailProb :
    halfErrorPKE.keyPairMaxFailProb () () = 1 / 2 := by
  rw [ExplicitCoinPKE.keyPairMaxFailProb]
  simp [halfErrorPKE_msgFailProb]

/-- The fixture's expected worst-message failure is exactly `1 / 2`. -/
theorem halfErrorPKE_deltaCorrect_half : halfErrorPKE.DeltaCorrect (1 / 2) := by
  have hkg : halfErrorPKE.keyGen = pure ((), ()) := rfl
  simp [ExplicitCoinPKE.DeltaCorrect, hkg, halfErrorPKE_keyPairMaxFailProb]

/-- Concrete salted-FO handler fixture backed by `halfErrorPKE`. -/
noncomputable def halfErrorScheme :
    Scheme Unit Unit Bool Bool Bool Unit Bool Unit Unit Unit where
  pke := halfErrorPKE
  sampleKey := pure ()
  jointPrefix _ := ()
  rejectionPrefix _ := ()
  rejectionSecret _ := ()

/-! ### Connected nonzero-error handler clients -/

abbrev HalfQuery := Query Unit Bool Bool Unit Unit Bool
abbrev HalfResponse := Response (JointPrefix := Unit) (M := Bool) (Salt := Bool)
  (RejectPrefix := Unit) (Sigma := Unit) (CT := Bool) Unit Bool
abbrev HalfState := CacheState Unit Bool Bool Unit Unit Bool Unit Bool

noncomputable def halfJointInput : JointInput Unit Bool Bool :=
  halfErrorScheme.jointInput () false false

def halfCiphertext : Ciphertext Bool Bool := ⟨false, false⟩

def halfChallenge : Ciphertext Bool Bool := ⟨true, true⟩

/-- This client consumes both projections of one fused reply. The projections have distinct types,
so reversing the source order is rejected rather than hidden by a symmetric Boolean predicate. -/
noncomputable def halfDirectProgram : OracleComp HalfResponse Bool := do
  let reply ← OracleComp.query (Query.joint halfJointInput)
  return (reply.key == ()) && (reply.coins == false)

/-- The decapsulation-only client exercises the concrete real decrypt/re-encrypt path and the
keyless patched-cache path with no external joint query. -/
def halfDecapsProgram : OracleComp HalfResponse Bool := do
  let reply ← OracleComp.query (Query.decaps halfCiphertext)
  return reply.isSome

/-- A nontrivial completion client: decapsulation prefetches the decoded joint coordinate in the
proof-only world, then a direct query consumes both the cached key and coin. -/
noncomputable def halfDecapsThenJointProgram : OracleComp HalfResponse Bool := do
  let decapsReply ← OracleComp.query (Query.decaps halfCiphertext)
  let jointReply ← OracleComp.query (Query.joint halfJointInput)
  return (decapsReply == some jointReply.key) && (jointReply.coins == false)

theorem halfDirectProgram_bounds : QueryBounds halfDirectProgram 1 0 := by
  refine ⟨?_, ?_⟩ <;>
    exact (OracleComp.IsCostBounded.query (Query.joint halfJointInput)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

theorem halfDecapsProgram_bounds : QueryBounds halfDecapsProgram 0 1 := by
  refine ⟨?_, ?_⟩ <;>
    exact (OracleComp.IsCostBounded.query (Query.decaps halfCiphertext)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

theorem halfDecapsThenJointProgram_bounds : QueryBounds halfDecapsThenJointProgram 1 1 := by
  refine ⟨?_, ?_⟩ <;>
    exact (OracleComp.IsCostBounded.query (Query.decaps halfCiphertext)).bind fun _ =>
      (OracleComp.IsCostBounded.query (Query.joint halfJointInput)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- Local correctness-bad predicate for the connected fixture. -/
def halfBad (st : HalfState) : Prop := ¬halfErrorScheme.GoodCache () () st

/-- One direct joint query creates the concrete `CORR` witness with probability exactly `1 / 2`.
This is the nonvacuous `(qRO,qD) = (1,0)` execution. -/
theorem halfDirect_bad_probability :
    (halfErrorScheme.realHandler () () halfChallenge (Query.joint halfJointInput)
      ({} : HalfState)).toOuterMeasure {z | halfBad z.2} = ENNReal.ofReal (1 / 2 : ℝ) := by
  simpa only [halfBad, halfErrorScheme, halfJointInput, halfErrorPKE_msgFailProb] using
    (halfErrorScheme.realHandler_joint_bad_eq_msgFailProb () () halfChallenge halfJointInput
      (st := ({} : HalfState)) (by simp) rfl (by simp [halfJointInput, Scheme.jointInput]))

/-- One nonchallenge decapsulation performs the implicit joint lookup and creates the same
concrete witness with probability exactly `1 / 2`. This is the nonvacuous `(0,1)` execution. -/
theorem halfDecaps_bad_probability :
    (halfErrorScheme.realHandler () () halfChallenge (Query.decaps halfCiphertext)
      ({} : HalfState)).toOuterMeasure {z | halfBad z.2} = ENNReal.ofReal (1 / 2 : ℝ) := by
  simpa only [halfBad, halfErrorScheme, halfErrorPKE_msgFailProb] using
    (halfErrorScheme.realHandler_decaps_bad_eq_msgFailProb () () halfChallenge
      halfCiphertext false (st := ({} : HalfState))
        (by simp [halfCiphertext, halfChallenge]) (by simp) rfl rfl)

/-- Direct-query execution under the real concrete handler. -/
noncomputable def halfDirectReal : PMF Bool :=
  ((OracleComp.interpret (halfErrorScheme.realHandler () () halfChallenge)
    halfDirectProgram).run ({} : HalfState)).map Prod.fst

/-- Direct-query execution under the keyless concrete handler. -/
noncomputable def halfDirectSimulated : PMF Bool :=
  ((OracleComp.interpret (halfErrorScheme.simHandler () halfChallenge)
    halfDirectProgram).run ({} : HalfState)).map Prod.fst

/-- Decapsulation-only execution under the real concrete handler. -/
noncomputable def halfDecapsReal : PMF Bool :=
  ((OracleComp.interpret (halfErrorScheme.realHandler () () halfChallenge)
    halfDecapsProgram).run ({} : HalfState)).map Prod.fst

/-- Decapsulation-only execution under the keyless concrete handler. -/
noncomputable def halfDecapsSimulated : PMF Bool :=
  ((OracleComp.interpret (halfErrorScheme.simHandler () halfChallenge)
    halfDecapsProgram).run ({} : HalfState)).map Prod.fst

/-- The concrete direct-query hop uses the direct `qRO` coefficient and the fixture's exact
fixed-key error `1 / 2`. -/
theorem halfDirectConcrete_closeTo :
    CloseTo halfDirectReal halfDirectSimulated
      (((1 + 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ)) := by
  simpa only [halfDirectReal, halfDirectSimulated, halfErrorScheme,
    halfErrorPKE_keyPairMaxFailProb] using
    (halfErrorScheme.closeTo_run_realHandler_simHandler () () halfChallenge halfDirectProgram
      halfDirectProgram_bounds)

/-- The concrete decapsulation-only hop uses the independent `qD` coefficient. -/
theorem halfDecapsConcrete_closeTo :
    CloseTo halfDecapsReal halfDecapsSimulated
      (((0 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ)) := by
  simpa only [halfDecapsReal, halfDecapsSimulated, halfErrorScheme,
    halfErrorPKE_keyPairMaxFailProb] using
    (halfErrorScheme.closeTo_run_realHandler_simHandler () () halfChallenge halfDecapsProgram
      halfDecapsProgram_bounds)

/-- The decaps-then-joint client checks the completion-valued relation rather than equality of
the private lazy caches. -/
example :
    CloseTo
      (((OracleComp.interpret (halfErrorScheme.realHandler () () halfChallenge)
        halfDecapsThenJointProgram).run ({} : HalfState)).map Prod.fst)
      (((OracleComp.interpret (halfErrorScheme.simHandler () halfChallenge)
        halfDecapsThenJointProgram).run ({} : HalfState)).map Prod.fst)
      (((1 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ)) := by
  simpa only [halfErrorScheme, halfErrorPKE_keyPairMaxFailProb] using
    (halfErrorScheme.closeTo_run_realHandler_simHandler () () halfChallenge
      halfDecapsThenJointProgram halfDecapsThenJointProgram_bounds)

/-- Challenge decapsulation is rejected by the dispatcher before either concrete decapsulation
implementation changes its caches. -/
example (st : HalfState) :
    halfErrorScheme.realHandler () () halfChallenge (Query.decaps halfChallenge) st =
      PMF.pure (none, st) := by
  exact halfErrorScheme.realHandler_decaps_challenge () () halfChallenge st

noncomputable def halfRejectionInput : RejectionInput Unit Unit Bool Bool :=
  halfErrorScheme.rejectionInput () () halfCiphertext

/-- The post-secret-seed-guessing `J` query is executed by the concrete handler and cannot
create a local PKE correctness witness. -/
theorem halfRejection_bad_probability :
    (halfErrorScheme.realHandler () () halfChallenge (Query.rejection halfRejectionInput)
      ({} : HalfState)).toOuterMeasure {z | halfBad z.2} = 0 := by
  simpa only [halfBad] using
    (halfErrorScheme.realHandler_rejection_bad_eq_zero () () halfChallenge halfRejectionInput
      (st := ({} : HalfState)) (by simp))

/-- `J` remains a distinct source-shaped query and costs nothing in the correctness accounting. -/
example : Query.jointCost (Query.rejection halfRejectionInput : HalfQuery) = 0 := rfl

example : Query.decapsCost (Query.rejection halfRejectionInput : HalfQuery) = 0 := rfl

/-! The private fixture below guards the distinction between the target `LD` coordinate and an
off-target fused-oracle key. Both queries use the same message, salt and derived ciphertext. -/

private noncomputable def boolPrefixPKE : ExplicitCoinPKE Unit Unit Unit Unit Unit where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ _ _ := ()
  dec _ _ := some ()

private noncomputable def boolPrefixScheme :
    Scheme Unit Unit Unit Unit Unit Bool Unit Unit Unit Bool where
  pke := boolPrefixPKE
  sampleKey := ProbComp.uniform Bool
  jointPrefix _ := false
  rejectionPrefix _ := ()
  rejectionSecret _ := ()

private abbrev BoolPrefixState := CacheState Bool Unit Unit Unit Unit Unit Bool Unit

private noncomputable def boolTargetInput : JointInput Bool Unit Unit :=
  boolPrefixScheme.jointInput () () ()

private noncomputable def boolOffTargetInput : JointInput Bool Unit Unit :=
  { boolTargetInput with keyPrefix := !boolTargetInput.keyPrefix }

private noncomputable def boolOffTargetThenTargetRun : PMF (Bool × BoolPrefixState) :=
  (boolPrefixScheme.simJoint () boolOffTargetInput {}).bind fun offTarget =>
    (boolPrefixScheme.simJoint () boolTargetInput offTarget.2).map fun target =>
      (offTarget.1.key == target.1.key, target.2)

private noncomputable def boolOffTargetState (key : Bool) : BoolPrefixState :=
  { jointCache := [(boolOffTargetInput, ⟨key, ()⟩)] }

private noncomputable def boolTargetState (offTarget target : Bool) : BoolPrefixState :=
  { jointCache :=
      [(boolTargetInput, ⟨target, ()⟩), (boolOffTargetInput, ⟨offTarget, ()⟩)]
    decapsCache := [(⟨(), ()⟩, target)] }

private theorem boolOffTarget_run :
    (boolPrefixScheme.simJoint () boolOffTargetInput)
        ({} : BoolPrefixState) =
      (PMF.uniformOfFintype Bool).map fun key =>
        (⟨key, ()⟩, boolOffTargetState key) := by
  have hoff : boolOffTargetInput ≠
      boolPrefixScheme.jointInput () boolOffTargetInput.message boolOffTargetInput.salt := by
    rw [show boolOffTargetInput.message = () from Subsingleton.elim _ _]
    rw [show boolOffTargetInput.salt = () from Subsingleton.elim _ _]
    change boolOffTargetInput ≠ boolTargetInput
    unfold boolOffTargetInput
    intro h
    have hprefix := congrArg JointInput.keyPrefix h
    apply Bool.not_ne_self boolTargetInput.keyPrefix
    simpa only using hprefix
  rw [boolPrefixScheme.simJoint_of_lookup_none_ne () boolOffTargetInput {} rfl hoff]
  simp [boolPrefixScheme, boolPrefixPKE, boolOffTargetState]

private theorem boolTarget_run (offTarget : Bool) :
    (boolPrefixScheme.simJoint () boolTargetInput)
        (boolOffTargetState offTarget) =
      (PMF.uniformOfFintype Bool).map fun target =>
        (⟨target, ()⟩, boolTargetState offTarget target) := by
  have htarget : boolTargetInput =
      boolPrefixScheme.jointInput () boolTargetInput.message boolTargetInput.salt := by
    rw [show boolTargetInput.message = () from Subsingleton.elim _ _]
    rw [show boolTargetInput.salt = () from Subsingleton.elim _ _]
    rfl
  have hne : boolTargetInput ≠ boolOffTargetInput := by
    unfold boolOffTargetInput
    intro h
    have hprefix := congrArg JointInput.keyPrefix h
    apply Bool.not_ne_self boolTargetInput.keyPrefix
    simpa only using hprefix.symm
  have hlookup : (boolOffTargetState offTarget).jointCache.lookup boolTargetInput = none := by
    simp [boolOffTargetState, hne]
  rw [boolPrefixScheme.simJoint_of_lookup_none_eq () boolTargetInput _ hlookup htarget]
  simp [boolPrefixScheme, boolPrefixPKE, boolTargetState, boolOffTargetState]

private theorem boolOffTarget_ld_unchanged :
    ((boolPrefixScheme.simJoint () boolOffTargetInput)
      ({} : BoolPrefixState)).map
        (fun z => z.2.decapsCache) = PMF.pure [] := by
  rw [boolOffTarget_run]
  rw [PMF.map_comp]
  exact PMF.map_const _ _

private theorem boolOffTargetThenTarget_law :
    boolOffTargetThenTargetRun.map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun offTarget =>
        (PMF.uniformOfFintype Bool).map fun target => offTarget == target := by
  rw [boolOffTargetThenTargetRun]
  rw [boolOffTarget_run, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  apply PMF.bind_congr_on_support
  intro offTarget _
  rw [boolTarget_run]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem boolOffTargetThenTarget_probability :
    (boolOffTargetThenTargetRun.map Prod.fst) true = 1 / 2 := by
  rw [boolOffTargetThenTarget_law, PMF.bind_apply, tsum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_beq,
    PMF.map_apply, Bool.true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, tsum_fintype,
    Fintype.univ_bool, Finset.sum_ite_eq', Finset.mem_insert, Bool.false_eq_true,
    Finset.mem_singleton, or_true, ↓reduceIte, Bool.true_beq, or_false, one_div]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-! ### Challenge-aware randomized clients, G-consistency, and `+ 1` tightness -/

/-- A genuinely randomized challenge `(message, salt)` setup; both games sample this same law
and derive `(c*, k*)` and the initial oracle state `st₀` through the joint oracle. -/
noncomputable def halfChallengeSetup (_ : Unit) : ProbComp (Bool × Bool) := do
  let salt ← ProbComp.uniform Bool
  return (false, salt)

/-- Fixed-tape program that inspects all three public challenge fields. -/
def halfChallengeProgram (challenge : KEM.Challenge Unit (Ciphertext Bool Bool) Unit) :
    OracleComp HalfResponse Bool := do
  let reply ← OracleComp.query
    (Query.joint (⟨(), false, challenge.ct.salt⟩ : JointInput Unit Bool Bool))
  return (challenge.pk == ()) && (reply.key == challenge.key) &&
    (reply.coins == challenge.ct.salt)

/-- Explicit-coin adversary with a challenge-aware deterministic program on each tape. -/
noncomputable def halfRandomizedAdversary :
    RandomizedAdversary Unit Unit Bool Bool Unit Unit Bool Unit Bool where
  Coins := Unit
  coins := pure ()
  run _ challenge := halfChallengeProgram challenge

theorem halfRandomizedAdversary_bounded : halfRandomizedAdversary.QueryBounded 1 0 := by
  intro _ challenge
  change QueryBounds (halfChallengeProgram challenge) 1 0
  refine ⟨?_, ?_⟩ <;>
    exact (OracleComp.IsCostBounded.query
      (Query.joint (⟨(), false, challenge.ct.salt⟩ : JointInput Unit Bool Bool))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- The public randomized theorem accepts a full challenge-aware adversary with challenge
encapsulation coupled to the initial oracle cache, yielding the `(qRO + qD + 1) * δ` bound. -/
example :
    (Game.advantage
      (halfErrorScheme.randomizedRealHandlerGame halfChallengeSetup halfRandomizedAdversary)
      (halfErrorScheme.randomizedSimHandlerGame halfChallengeSetup halfRandomizedAdversary) : ℝ) ≤
      ((1 + 0 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
  exact halfErrorScheme.advantage_randomizedRealHandler_simHandler_le
    halfChallengeSetup halfRandomizedAdversary halfRandomizedAdversary_bounded
    halfErrorPKE_deltaCorrect_half

/-! ### Quarter-error fixture: `G`-consistency and necessity of the `+ 1` query term -/

/-- Explicit-coin PKE over `Bool` messages and `Fin 4` coins with decryption failure iff
`coins = 0`, giving `msgFailProb = 1 / 4` and `DeltaCorrect (1 / 4)`. -/
noncomputable def quarterErrorPKE : ExplicitCoinPKE Unit Unit Bool (Fin 4) Bool where
  keyGen := pure ((), ())
  sampleCoins := ProbComp.uniform (Fin 4)
  encDet _ message coins := if coins = 0 then !message else message
  dec _ ciphertext := some ciphertext

theorem quarterErrorPKE_msgFailProb (message : Bool) :
    quarterErrorPKE.msgFailProb () () message = 1 / 4 := by
  rw [ExplicitCoinPKE.msgFailProb, quarterErrorPKE]
  simp only [ProbComp.eval_uniform, PMF.toOuterMeasure_apply, tsum_fintype, Fin.sum_univ_four]
  cases message <;> simp [Set.indicator]

theorem quarterErrorPKE_keyPairMaxFailProb :
    quarterErrorPKE.keyPairMaxFailProb () () = 1 / 4 := by
  rw [ExplicitCoinPKE.keyPairMaxFailProb]
  simp [quarterErrorPKE_msgFailProb]

theorem quarterErrorPKE_deltaCorrect_quarter : quarterErrorPKE.DeltaCorrect (1 / 4) := by
  have hkg : quarterErrorPKE.keyGen = pure ((), ()) := rfl
  simp [ExplicitCoinPKE.DeltaCorrect, hkg, quarterErrorPKE_keyPairMaxFailProb]

/-- Salted-FO fixture with uniform `Fin 4` session keys and `1 / 4` decryption-failure rate. -/
noncomputable def quarterErrorScheme :
    Scheme Unit Unit Bool (Fin 4) Bool Unit Bool Unit Unit (Fin 4) where
  pke := quarterErrorPKE
  sampleKey := ProbComp.uniform (Fin 4)
  jointPrefix _ := ()
  rejectionPrefix _ := ()
  rejectionSecret _ := ()

/-- Challenge `(message, salt)` setup fixing `m* = false` and sampling a uniform Boolean salt. -/
noncomputable def quarterChallengeSetup (_ : Unit) : ProbComp (Bool × Bool) := do
  let salt ← ProbComp.uniform Bool
  return (false, salt)

/-- Adversary that re-queries `G` on the challenge's `(pk, m*, salt*)` and checks that both the
returned key and re-encrypted ciphertext match the public challenge. -/
noncomputable def quarterConsistencyAdv :
    RandomizedAdversary Unit Unit Bool Bool Unit Unit Bool (Fin 4) (Fin 4) where
  Coins := Unit
  coins := pure ()
  run _ challenge := do
    let reply ← OracleComp.query
      (Query.joint (quarterErrorScheme.jointInput () false challenge.ct.salt))
    return (reply.key == challenge.key) &&
      (quarterErrorPKE.encDet () false reply.coins == challenge.ct.pke)

/-- Challenge encapsulation in `randomizedRealHandlerGame` is `G`-consistent with probability `1`:
a subsequent adversary `.joint` query on the challenge's `(pk, m*, salt*)` always recovers both
`challenge.key` and `challenge.ct.pke` (even over nontrivial uniform `Fin 4` keys). -/
theorem quarterConsistency_real_eq_pure_true :
    quarterErrorScheme.randomizedRealHandlerGame quarterChallengeSetup quarterConsistencyAdv =
      PMF.pure true := by
  have hkg : quarterErrorScheme.pke.keyGen = pure ((), ()) := rfl
  have henc : quarterErrorScheme.pke.encDet = quarterErrorPKE.encDet := rfl
  simp only [Scheme.randomizedRealHandlerGame, quarterChallengeSetup, quarterConsistencyAdv, hkg,
    ProbComp.eval_pure, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun salt _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun init hinit => ?_).trans (PMF.bind_const _ _)
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, Scheme.realHandler, Query.dispatch, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, henc]
  rw [quarterErrorScheme.realJoint_repeat_of_mem_support () () _ hinit]
  simp only [PMF.pure_bind, beq_self_eq_true, Bool.and_self]

/-- Challenge encapsulation in `randomizedSimHandlerGame` is likewise `G`-consistent with
probability `1`. -/
theorem quarterConsistency_sim_eq_pure_true :
    quarterErrorScheme.randomizedSimHandlerGame quarterChallengeSetup quarterConsistencyAdv =
      PMF.pure true := by
  have hkg : quarterErrorScheme.pke.keyGen = pure ((), ()) := rfl
  have henc : quarterErrorScheme.pke.encDet = quarterErrorPKE.encDet := rfl
  simp only [Scheme.randomizedSimHandlerGame, quarterChallengeSetup, quarterConsistencyAdv, hkg,
    ProbComp.eval_pure, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun salt _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun init hinit => ?_).trans (PMF.bind_const _ _)
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, Scheme.simHandler, Query.dispatch, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, henc]
  rw [quarterErrorScheme.simJoint_repeat_of_mem_support () _ hinit]
  simp only [PMF.pure_bind, beq_self_eq_true, Bool.and_self]

/-- Probability-`1` `G`-consistency in both `randomizedRealHandlerGame` and
`randomizedSimHandlerGame`. -/
example :
    Game.succProbability
        (quarterErrorScheme.randomizedRealHandlerGame quarterChallengeSetup quarterConsistencyAdv) =
        1 ∧
      Game.succProbability
        (quarterErrorScheme.randomizedSimHandlerGame quarterChallengeSetup quarterConsistencyAdv) =
        1 :=
  ⟨Game.succProbability_eq_one_iff.mpr quarterConsistency_real_eq_pure_true,
   Game.succProbability_eq_one_iff.mpr quarterConsistency_sim_eq_pure_true⟩

/-- `1`-query adversary (`qRO = 1`, `qD = 0`) that queries the opposite plaintext `m' = true` under
the challenge salt and tests whether the returned key collides with `challenge.key`. -/
noncomputable def quarterCollisionAdv :
    RandomizedAdversary Unit Unit Bool Bool Unit Unit Bool (Fin 4) (Fin 4) where
  Coins := Unit
  coins := pure ()
  run _ challenge := do
    let reply ← OracleComp.query
      (Query.joint (quarterErrorScheme.jointInput () true challenge.ct.salt))
    return (reply.key == challenge.key)

theorem quarterCollisionAdv_bounded : quarterCollisionAdv.QueryBounded 1 0 := by
  intro _ challenge
  refine ⟨?_, ?_⟩ <;>
    exact (OracleComp.IsCostBounded.query
      (Query.joint (quarterErrorScheme.jointInput () true challenge.ct.salt))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

private theorem uniform_fin4_beq_apply_true (k : Fin 4) :
    ((PMF.uniformOfFintype (Fin 4)).map (fun k' => k' == k)) true = 1 / 4 := by
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    tsum_fintype, beq_iff_eq, eq_comm (a := true), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [one_div]

private theorem quarterCollision_real_step (salt : Bool) (rStar kStar : Fin 4)
    (dc : List (Ciphertext Bool Bool × Fin 4)) (hdc : dc.lookup ⟨true, salt⟩ = none) :
    ((quarterErrorScheme.realJoint () () (quarterErrorScheme.jointInput () true salt)
      { jointCache := [(quarterErrorScheme.jointInput () false salt, ⟨kStar, rStar⟩)],
        decapsCache := dc }).bind (fun z => PMF.pure (z.1.key == kStar))) true = 1 / 4 := by
  have hlookup : List.lookup (quarterErrorScheme.jointInput () true salt)
      [(quarterErrorScheme.jointInput () false salt, JointReply.mk kStar rStar)] = none := by
    simp [quarterErrorScheme, Scheme.jointInput]
  have hne : (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide
  change ((quarterErrorScheme.realJoint () () (quarterErrorScheme.jointInput () true salt) _).map
    (fun z => z.1.key == kStar)) true = 1 / 4
  rw [quarterErrorScheme.realJoint_of_lookup_none_eq () () _ _ hlookup rfl,
    PMF.map_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  simp only [quarterErrorScheme, quarterErrorPKE, Scheme.jointInput, ProbComp.eval_uniform,
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.isValue, hne.1, hne.2.1,
    hne.2.2, ↓reduceIte, Bool.not_true, Option.some.injEq, Bool.false_eq_true, hdc,
    PMF.map_comp, Function.comp_def, uniform_fin4_beq_apply_true]
  ennreal_to_real
  norm_num

private theorem quarterCollision_real_apply_true :
    (quarterErrorScheme.randomizedRealHandlerGame quarterChallengeSetup quarterCollisionAdv) true =
      1 / 4 := by
  have hne : (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide
  have hsalt (salt : Bool) :
      ((quarterErrorScheme.realJoint () () (quarterErrorScheme.jointInput () false salt) {}).bind
        fun init =>
          let ct : Ciphertext Bool Bool :=
            ⟨quarterErrorScheme.pke.encDet () false init.1.coins, salt⟩
          ((OracleComp.interpret (quarterErrorScheme.realHandler () () ct)
            (do
              let reply ← OracleComp.query
                (Query.joint (quarterErrorScheme.jointInput () true salt))
              return (reply.key == init.1.key))).run init.2).map Prod.fst) true = 1 / 4 := by
    rw [quarterErrorScheme.realJoint_of_lookup_none_eq () () _ {} rfl rfl]
    have hcoins : ProbComp.eval quarterErrorScheme.pke.sampleCoins =
        PMF.uniformOfFintype (Fin 4) := ProbComp.eval_uniform _
    have hkey : ProbComp.eval quarterErrorScheme.sampleKey =
        PMF.uniformOfFintype (Fin 4) := ProbComp.eval_uniform _
    have henc : ∀ r : Fin 4, quarterErrorScheme.pke.encDet () false r =
        if r = 0 then true else false := fun _ => rfl
    have hdec : ∀ c : Bool, quarterErrorScheme.pke.dec () c = some c := fun _ => rfl
    have hmsg : (quarterErrorScheme.jointInput () false salt).message = false := rfl
    have hslt : (quarterErrorScheme.jointInput () false salt).salt = salt := rfl
    rw [PMF.bind_bind, PMF.bind_apply, hcoins, tsum_fintype, Fin.sum_univ_four]
    simp only [hmsg, hslt, henc, hdec, hkey, List.lookup_nil, PMF.uniformOfFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, Fin.isValue, hne.1, hne.2.1, hne.2.2, ↓reduceIte,
      Option.some.injEq, Bool.true_eq_false, PMF.bind_map, Function.comp_def,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.run_interpret_pure,
      Scheme.realHandler, Query.dispatch, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map]
    have hdc0 : ([] : List (Ciphertext Bool Bool × Fin 4)).lookup ⟨true, salt⟩ = none := rfl
    have hdc1 (k : Fin 4) :
        ([(⟨false, salt⟩, k)] : List (Ciphertext Bool Bool × Fin 4)).lookup
          ⟨true, salt⟩ = none := by
      simp
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      tsum_fintype, Fin.sum_univ_four]
    have h0 (k : Fin 4) := quarterCollision_real_step salt 0 k [] hdc0
    have h1 (k : Fin 4) := quarterCollision_real_step salt 1 k [(⟨false, salt⟩, k)] (hdc1 k)
    have h2 (k : Fin 4) := quarterCollision_real_step salt 2 k [(⟨false, salt⟩, k)] (hdc1 k)
    have h3 (k : Fin 4) := quarterCollision_real_step salt 3 k [(⟨false, salt⟩, k)] (hdc1 k)
    simp only [PMF.bind_apply] at h0 h1 h2 h3
    simp only [h0, h1, h2, h3]
    ennreal_to_real
    norm_num
  have hkg : quarterErrorScheme.pke.keyGen = pure ((), ()) := rfl
  simp only [Scheme.randomizedRealHandlerGame, quarterChallengeSetup, quarterCollisionAdv, hkg,
    ProbComp.eval_pure, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  simp only [hsalt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem quarterCollision_sim_step (salt cStar : Bool) (rStar kStar : Fin 4) :
    ((quarterErrorScheme.simJoint () (quarterErrorScheme.jointInput () true salt)
      { jointCache := [(quarterErrorScheme.jointInput () false salt, ⟨kStar, rStar⟩)],
        decapsCache := [(⟨cStar, salt⟩, kStar)] }).bind
      (fun z => PMF.pure (z.1.key == kStar))) true =
      if cStar = false then 7 / 16 else 13 / 16 := by
  have hlookup : List.lookup (quarterErrorScheme.jointInput () true salt)
      [(quarterErrorScheme.jointInput () false salt, JointReply.mk kStar rStar)] = none := by
    simp [quarterErrorScheme, Scheme.jointInput]
  have hne : (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide
  have htf : (({ pke := true, salt := salt } : Ciphertext Bool Bool) ==
      { pke := false, salt := salt }) = false := by simp
  have hft : (({ pke := false, salt := salt } : Ciphertext Bool Bool) ==
      { pke := true, salt := salt }) = false := by simp
  change ((quarterErrorScheme.simJoint () (quarterErrorScheme.jointInput () true salt) _).map
    (fun z => z.1.key == kStar)) true = _
  rw [quarterErrorScheme.simJoint_of_lookup_none_eq () _ _ hlookup rfl,
    PMF.map_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  cases cStar <;>
    · simp only [quarterErrorScheme, quarterErrorPKE, Scheme.jointInput, ProbComp.eval_uniform,
        PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.isValue, hne.1, hne.2.1,
        hne.2.2, ↓reduceIte, Bool.not_true, List.lookup_cons, List.lookup_nil, beq_self_eq_true,
        htf, hft, PMF.pure_map, PMF.pure_apply, PMF.map_comp, Function.comp_def,
        uniform_fin4_beq_apply_true, Bool.true_eq_false]
      ennreal_to_real
      norm_num

private theorem quarterCollision_sim_apply_true :
    (quarterErrorScheme.randomizedSimHandlerGame quarterChallengeSetup quarterCollisionAdv) true =
      17 / 32 := by
  have hne : (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide
  have hsalt (salt : Bool) :
      ((quarterErrorScheme.simJoint () (quarterErrorScheme.jointInput () false salt) {}).bind
        fun init =>
          let ct : Ciphertext Bool Bool :=
            ⟨quarterErrorScheme.pke.encDet () false init.1.coins, salt⟩
          ((OracleComp.interpret (quarterErrorScheme.simHandler () ct)
            (do
              let reply ← OracleComp.query
                (Query.joint (quarterErrorScheme.jointInput () true salt))
              return (reply.key == init.1.key))).run init.2).map Prod.fst) true = 17 / 32 := by
    rw [quarterErrorScheme.simJoint_of_lookup_none_eq () _ {} rfl rfl]
    have hcoins : ProbComp.eval quarterErrorScheme.pke.sampleCoins =
        PMF.uniformOfFintype (Fin 4) := ProbComp.eval_uniform _
    have hkey : ProbComp.eval quarterErrorScheme.sampleKey =
        PMF.uniformOfFintype (Fin 4) := ProbComp.eval_uniform _
    have henc : ∀ r : Fin 4, quarterErrorScheme.pke.encDet () false r =
        if r = 0 then true else false := fun _ => rfl
    have hmsg : (quarterErrorScheme.jointInput () false salt).message = false := rfl
    have hslt : (quarterErrorScheme.jointInput () false salt).salt = salt := rfl
    rw [PMF.bind_bind, PMF.bind_apply, hcoins, tsum_fintype, Fin.sum_univ_four]
    simp only [hmsg, hslt, henc, hkey, List.lookup_nil, PMF.uniformOfFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, Fin.isValue, hne.1, hne.2.1, hne.2.2, ↓reduceIte,
      PMF.bind_map, Function.comp_def, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, OracleComp.run_interpret_pure, Scheme.simHandler,
      Query.dispatch, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      tsum_fintype, Fin.sum_univ_four]
    have hs := quarterCollision_sim_step salt
    simp only [PMF.bind_apply] at hs
    simp only [hs, ↓reduceIte, Bool.true_eq_false]
    ennreal_to_real
    norm_num
  have hkg : quarterErrorScheme.pke.keyGen = pure ((), ()) := rfl
  simp only [Scheme.randomizedSimHandlerGame, quarterChallengeSetup, quarterCollisionAdv, hkg,
    ProbComp.eval_pure, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  simp only [hsalt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Concrete coupled bound (`(1 + 0 + 1) * (1 / 4) = 1 / 2 < 1`) and exact advantage `9 / 32`,
strictly exceeding the uncoupled `(1 + 0) * (1 / 4) = 8 / 32` bound and demonstrating that the
`+ 1` term from challenge encapsulation is necessary. -/
theorem quarterCollision_bound_and_tightness :
    let gReal :=
      quarterErrorScheme.randomizedRealHandlerGame quarterChallengeSetup quarterCollisionAdv
    let gSim :=
      quarterErrorScheme.randomizedSimHandlerGame quarterChallengeSetup quarterCollisionAdv
    (Game.advantage gReal gSim : ℝ) ≤ ((1 + 0 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ∧
      ((1 + 0 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) < 1 ∧
      Game.advantage gReal gSim = 9 / 32 ∧
      ((1 + 0 : ℕ) : ℝ) * (1 / 4 : ℝ) < (Game.advantage gReal gSim : ℝ) := by
  intro gReal gSim
  have hle : (Game.advantage gReal gSim : ℝ) ≤ ((1 + 0 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) :=
    quarterErrorScheme.advantage_randomizedRealHandler_simHandler_le
      quarterChallengeSetup quarterCollisionAdv quarterCollisionAdv_bounded
      quarterErrorPKE_deltaCorrect_quarter
  have hreal : Game.succProbability gReal = 1 / 4 :=
    Game.succProbability_eq_iff_apply_true_eq.mpr (by
      simpa only [ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using quarterCollision_real_apply_true)
  have hsim : Game.succProbability gSim = 17 / 32 :=
    Game.succProbability_eq_iff_apply_true_eq.mpr (by
      simpa only [ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_ofNat] using
        quarterCollision_sim_apply_true)
  have hle_succ : Game.succProbability gReal ≤ Game.succProbability gSim := by
    rw [hreal, hsim, ← NNReal.coe_le_coe]
    norm_num
  have hadv : Game.advantage gReal gSim = 9 / 32 := by
    apply NNReal.eq
    rw [Game.advantage_comm, Game.advantage_eq_tsub_of_le hle_succ, NNReal.coe_sub hle_succ,
      hsim, hreal]
    norm_num
  refine ⟨hle, by norm_num, hadv, ?_⟩
  rw [hadv]
  norm_num

end CslibFrontierTests.SaltedFOCorrectness
