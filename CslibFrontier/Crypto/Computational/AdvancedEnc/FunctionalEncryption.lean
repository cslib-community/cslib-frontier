/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.Encryption.Functional
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Functional Encryption: Adaptive/Selective IND-CPA, SIM → IND-CPA, and DDH-based IPFE

Extends `Cslib.Crypto.FE` (`CslibFrontier/Crypto/Computational/Encryption/Functional.lean`) with
uniform strict-oracle-PPT security games, simulation-based security (`SIM → IND-CPA`), and strict-
PPT Inner-Product Functional Encryption (`IPFE`) over any `PrimeOrderGroupFamily` with a concrete
and asymptotic reduction from `PrimeOrderGroupFamily.DDH`.

## Main definitions & results

* `WordFE`, `WordFunctionality`, `FEAdversaryOf`, `feAdaptiveExperiment`, `FEAdaptiveINDCPA`
  ([BonehShoup2023], §15.7, Attack Game 15.9 & Definition 15.14, pp. 660–661).
* `SelectiveFEAdversaryOf`, `feSelectiveExperiment`, `FESelectiveINDCPA`,
  `SelectiveFESimAdversaryOf`, `FESimulator`, `feSimRealExperiment`, `feSimIdealExperiment`,
  `FESelectiveSimSecure`, `advantage_feSelectiveExperiment_le_sim`, `isPPT_selectiveToSimAdversary`,
  `FESelectiveSimSecure.feSelectiveINDCPA` (`SIM → IND-CPA`).
* `IPFEMpk`, `IPFEMsk`, `IPFESk`, `IPFECiphertext`, `ipfeSetup`, `ipfeKeyGen`, `ipfeEncrypt`,
  `ipfeDecryptWord`, `ipfeFE`, `ipfeDecryptWord_ipfeEncryptWith`, `ipfeFE_correct`.
* `ipfeSelectiveGame`, `IPFESelectiveINDCPA`, `ipfeToDDHDistinguisher`,
  `isPPT_ipfeToDDHDistinguisher`, `ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true`,
  `advantage_ipfeSelectiveGame_le`, `DDH.ipfe_selectiveINDCPA`.
* Witnesses: `cleartext_feAdaptive_advantage_eq_one`, `not_feAdaptiveINDCPA_cleartext`,
  `not_feSelectiveSimSecure_cleartext`, `leakyIPFE_selective_advantage_eq_one`,
  `ipfe_nondegenerate_q7_witness`, `ipfeConcreteSlack_lt_one`,
  `constFE_selective_advantage_eq_zero`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.7 (Definitions 15.13–15.15, Attack Game 15.9, pp. 658–661).
* [M. Abdalla, F. Bourse, A. De Caro, D. Pointcheval, *Simple Functional Encryption Schemes for
  Inner Products*][AbdallaBourseDeCaroPointcheval2015] (PKC 2015; bibliographic background; exact
  section/page locators not verified in this formalization).
-/

public section

namespace Cslib.Crypto.AdvancedEnc

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Word-level FE families and adaptive/selective IND-CPA games -/

/-- A security-parameter-indexed family of functional encryption schemes (`Cslib.Crypto.FE`) whose
master public keys, master secret keys, function identifiers, function secret keys, and ciphertexts
are bit words and whose messages and outputs have types `Msg` and `Out`. -/
abbrev WordFE (Msg Out : Type) : Type :=
  ℕ → FE (List Bool) (List Bool) (List Bool) (List Bool) Msg (List Bool) Out

/-- A security-parameter-indexed family of functionalities (`Cslib.Crypto.FE.Functionality`) over
word-encoded function identifiers. -/
abbrev WordFunctionality (Msg Out : Type) : Type :=
  ℕ → FE.Functionality (List Bool) Msg Out

/-- Input to the first stage of an adaptive FE adversary: unary security parameter, master public
key word, and null function key word. -/
structure FEChooseInput where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Master public key word. -/
  mpk : List Bool
  /-- Public key for the null function identifier `ε`. -/
  skNull : List Bool

/-- Bit-string encoding of `FEChooseInput`: unary `secParam`, framed `mpk`, and `skNull`. -/
enc_structure encFEChooseInput : FEChooseInput where
  secParam : encUnary,
  mpk : encBits,
  skNull : encBits

/-- Input to the guessing stage of an FE adversary: unary security parameter, saved state, and
challenge ciphertext word. -/
structure FEGuessInput (State : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Adversary state carried across stages. -/
  state : State
  /-- Challenge ciphertext word. -/
  ct : List Bool

/-- Bit-string encoding of `FEGuessInput State` given `encState : State ↪ List Bool`. -/
enc_structure encFEGuessInput (State : Type) (encState : State ↪ List Bool) :
    FEGuessInput State where
  secParam : encUnary,
  state : encState,
  ct : encBits

/-- Input to the pre-challenge key-query stage of a selective FE adversary: unary security
parameter, commitment state, master public key word, and null function key word. -/
structure FESelectivePreInput (State₀ : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- State saved by the commitment stage. -/
  state₀ : State₀
  /-- Master public key word. -/
  mpk : List Bool
  /-- Public key for the null function identifier `ε`. -/
  skNull : List Bool

/-- Bit-string encoding of `FESelectivePreInput State₀`. -/
enc_structure encFESelectivePreInput (State₀ : Type) (encState₀ : State₀ ↪ List Bool) :
    FESelectivePreInput State₀ where
  secParam : encUnary,
  state₀ : encState₀,
  mpk : encBits,
  skNull : encBits

/-- An adaptive single-challenge functional encryption adversary ([BonehShoup2023], Section 15.7,
Attack Game 15.9, pp. 660–661) carrying a typed saved state with an injective word encoding. Both
stages query the word-level key-generation oracle on channel `Unit`. -/
structure FEAdversaryOf (Msg : Type) where
  /-- Saved state type passed from `choose` to `guess`. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, mpk, skNull)`, query the key-generation oracle and output a challenge
  message pair together with saved state. -/
  choose : ℕ → List Bool → List Bool → FunctionOracleComp Unit (MessagePair Msg × State)
  /-- Stage 2: given `(n, state, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility of an adaptive FE adversary. -/
structure FEAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : FEAdversaryOf Msg) : Prop where
  /-- Stage 1 is uniform strict oracle PPT on `(n, mpk, skNull)`. -/
  choose : IsOraclePPTOn (Operation := Unit) encFEChooseInput
    (encProd (encMessagePair encMsg) A.encState)
    (fun x => A.choose x.secParam x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State A.encState) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Logging key-generation oracle for adaptive FE Attack Game 15.9: answers `req.2` with a key
generated by `(E n).keyGen msk` and prepends the queried function word to the query log. -/
@[expose] def feLoggingKeyOracle {Msg Out : Type} (E : WordFE Msg Out) (n : ℕ)
    (msk : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) := fun log => do
  let sk ← (E n).keyGen msk req.2
  return (sk, req.2 :: log)

/-- Experiment `bit` of adaptive FE semantic security ([BonehShoup2023], Section 15.7, Attack
Game 15.9, pp. 660–661) for a word-level scheme family `E`, functionality family `F`, and
challenge-admissibility predicate `valid`. -/
@[expose] noncomputable def feAdaptiveExperiment {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (E : WordFE Msg Out)
    (F : WordFunctionality Msg Out) (A : FEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Experiment := do
  let (mpk, msk) ← (E n).setup
  let skNull ← (E n).keyGen msk (F n).null
  let ((pair, state), log₁) ←
    ((A.choose n mpk skNull).runState (feLoggingKeyOracle E n msk)).run []
  if valid n mpk pair.msg₀ pair.msg₁ then
    let ct ← (E n).encrypt mpk (pair.select bit)
    let (guess, log₂) ←
      ((A.guess n state ct).runState (feLoggingKeyOracle E n msk)).run log₁
    return guess && (F n).admissible log₂ pair
  else
    return false

/-- Asymptotic adaptive semantic security for functional encryption ([BonehShoup2023], Section 15.7,
Attack Game 15.9 and Definition 15.14, pp. 660–661): every uniform strict oracle-PPT adaptive
adversary has negligible distinguishing advantage between experiments `false` and `true` of
`feAdaptiveExperiment`. -/
@[expose] def FEAdaptiveINDCPA {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (feAdaptiveExperiment valid E F A false n))
    (fun A n => ProbComp.eval (feAdaptiveExperiment valid E F A true n))
    (FEAdversaryOf.IsPPT encMsg)

/-- A selective single-challenge FE adversary: before seeing `mpk`, it commits to a challenge
message pair `(msg₀, msg₁)` and saved state `State₀`; it then queries the key-generation oracle
both before and after receiving the challenge ciphertext. -/
structure SelectiveFEAdversaryOf (Msg : Type) where
  /-- State saved from the commitment stage to pre-challenge queries. -/
  State₀ : Type
  /-- Injective bit-string encoding of `State₀`. -/
  encState₀ : State₀ ↪ List Bool
  /-- State saved from pre-challenge queries to the guessing stage. -/
  State₁ : Type
  /-- Injective bit-string encoding of `State₁`. -/
  encState₁ : State₁ ↪ List Bool
  /-- Stage 0: commit to the challenge pair and initial state from `1ⁿ` alone. -/
  commit : ℕ → ProbComp (MessagePair Msg × State₀)
  /-- Stage 1: given `(n, st₀, mpk, skNull)`, query the key-generation oracle and output `st₁`. -/
  preQuery : ℕ → State₀ → List Bool → List Bool → FunctionOracleComp Unit State₁
  /-- Stage 2: given `(n, st₁, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State₁ → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict (oracle) PPT admissibility of a selective FE adversary. -/
structure SelectiveFEAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : SelectiveFEAdversaryOf Msg) : Prop where
  /-- Stage 0 is uniform strict PPT on `1ⁿ`. -/
  commit : IsPPTOn encUnary (encProd (encMessagePair encMsg) A.encState₀) A.commit
  /-- Stage 1 is uniform strict oracle PPT on `(n, st₀, mpk, skNull)`. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encFESelectivePreInput A.State₀ A.encState₀) A.encState₁
    (fun x => A.preQuery x.secParam x.state₀ x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, st₁, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State₁ A.encState₁) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Guarded key-generation oracle for selective FE security: answers query `fWord` with
`(E n).keyGen msk fWord` when `(F n).eval fWord pair.msg₀ = (F n).eval fWord pair.msg₁`, and
refuses inadmissible queries with `[]`. -/
@[expose] def feSelectiveKeyOracle {Msg Out : Type} [DecidableEq Out]
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (n : ℕ)
    (msk : List Bool) (pair : MessagePair Msg) (req : Unit × List Bool) :
    ProbComp (List Bool) :=
  if decide ((F n).eval req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁) then
    (E n).keyGen msk req.2
  else
    pure []

/-- Experiment `bit` of selective FE IND-CPA security with guarded key-generation oracle. -/
@[expose] noncomputable def feSelectiveExperiment {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (E : WordFE Msg Out)
    (F : WordFunctionality Msg Out) (A : SelectiveFEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Experiment := do
  let (pair, st₀) ← A.commit n
  let (mpk, msk) ← (E n).setup
  if valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁) then
    let skNull ← (E n).keyGen msk (F n).null
    let oracle := feSelectiveKeyOracle E F n msk pair
    let st₁ ← (A.preQuery n st₀ mpk skNull).run oracle
    let ct ← (E n).encrypt mpk (pair.select bit)
    (A.guess n st₁ ct).run oracle
  else
    return false

/-- Asymptotic selective IND-CPA security (`s-IND-CPA`) for a word-level functional encryption
scheme family `E` and functionality family `F`. -/
@[expose] def FESelectiveINDCPA {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (feSelectiveExperiment valid E F A false n))
    (fun A n => ProbComp.eval (feSelectiveExperiment valid E F A true n))
    (SelectiveFEAdversaryOf.IsPPT encMsg)

/-! ### Simulation-based FE security and `SIM → IND-CPA` -/

/-- A single-message selective simulation adversary for functional encryption: commits to one
message `msg` and state `st₀` before setup, then runs pre- and post-challenge key-oracle stages
returning a Boolean distinguishing guess. -/
structure SelectiveFESimAdversaryOf (Msg : Type) where
  /-- State saved from message commitment to pre-challenge queries. -/
  State₀ : Type
  /-- Injective bit-string encoding of `State₀`. -/
  encState₀ : State₀ ↪ List Bool
  /-- State saved from pre-challenge queries to the guessing stage. -/
  State₁ : Type
  /-- Injective bit-string encoding of `State₁`. -/
  encState₁ : State₁ ↪ List Bool
  /-- Stage 0: commit to a single challenge message and initial state. -/
  commit : ℕ → ProbComp (Msg × State₀)
  /-- Stage 1: given `(n, st₀, mpk, skNull)`, query the key-generation oracle and output `st₁`. -/
  preQuery : ℕ → State₀ → List Bool → List Bool → FunctionOracleComp Unit State₁
  /-- Stage 2: given `(n, st₁, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State₁ → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict (oracle) PPT admissibility of a single-message selective FE simulation
adversary. -/
structure SelectiveFESimAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (B : SelectiveFESimAdversaryOf Msg) : Prop where
  /-- Stage 0 is uniform strict PPT on `1ⁿ`. -/
  commit : IsPPTOn encUnary (encProd encMsg B.encState₀) B.commit
  /-- Stage 1 is uniform strict oracle PPT on `(n, st₀, mpk, skNull)`. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encFESelectivePreInput B.State₀ B.encState₀) B.encState₁
    (fun x => B.preQuery x.secParam x.state₀ x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, st₁, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput B.State₁ B.encState₁) encBool
    (fun x => B.guess x.secParam x.state x.ct)

/-- A stateful simulator for single-message selective functional encryption: it generates `(mpk,
skNull)`, simulates key queries given only `(fWord, F.eval fWord m)`, and simulates the challenge
ciphertext given only `F.eval F.null m` — never receiving the plaintext `m`. -/
structure FESimulator (Out : Type) where
  /-- Internal simulator state maintained across setup, key queries, and challenge simulation. -/
  SimState : Type
  /-- Simulated setup outputting `(mpk, skNull, simState)`. -/
  simSetup : ℕ → ProbComp (List Bool × List Bool × SimState)
  /-- Simulated key-generation handler receiving `(n, fWord, F.eval fWord m, simState)`. -/
  simKey : ℕ → List Bool → Option Out → SimState → ProbComp (List Bool × SimState)
  /-- Simulated challenge encryption receiving `(n, simState, F.eval F.null m)`. -/
  simEncrypt : ℕ → SimState → Option Out → ProbComp (List Bool × SimState)

/-- Real-world experiment for single-message selective FE simulation security. -/
@[expose] noncomputable def feSimRealExperiment {Msg Out : Type}
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out)
    (B : SelectiveFESimAdversaryOf Msg) (n : ℕ) : Experiment := do
  let (msg, st₀) ← B.commit n
  let (mpk, msk) ← (E n).setup
  let skNull ← (E n).keyGen msk (F n).null
  let oracle : Unit × List Bool → ProbComp (List Bool) := fun req => (E n).keyGen msk req.2
  let st₁ ← (B.preQuery n st₀ mpk skNull).run oracle
  let ct ← (E n).encrypt mpk msg
  (B.guess n st₁ ct).run oracle

/-- Ideal-world experiment for single-message selective FE simulation security: the simulator `Sim`
receives only `F.eval F.null msg` and `F.eval fWord msg` on queried functions `fWord`. -/
@[expose] noncomputable def feSimIdealExperiment {Msg Out : Type}
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (B : SelectiveFESimAdversaryOf Msg) (n : ℕ) : Experiment := do
  let (msg, st₀) ← B.commit n
  let (mpk, skNull, simSt₀) ← Sim.simSetup n
  let simOracle : Unit × List Bool → StateT Sim.SimState ProbComp (List Bool) :=
    fun req st => Sim.simKey n req.2 ((F n).eval req.2 msg) st
  let (st₁, simSt₁) ← ((B.preQuery n st₀ mpk skNull).runState simOracle).run simSt₀
  let (ct, simSt₂) ← Sim.simEncrypt n simSt₁ ((F n).eval (F n).null msg)
  let (guess, _) ← ((B.guess n st₁ ct).runState simOracle).run simSt₂
  return guess

/-- Single-message selective simulation-based FE security (`FESelectiveSimSecure`, novel to this
library): there exists a simulator `Sim` such that every uniform strict (oracle) PPT single-message
adversary has negligible advantage distinguishing `feSimRealExperiment` from
`feSimIdealExperiment`. Implies `FESelectiveINDCPA` for polynomial-time functionalities
(`FESelectiveSimSecure.feSelectiveINDCPA`). -/
@[expose] def FESelectiveSimSecure {Msg Out : Type}
    (encMsg : Msg ↪ List Bool) (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  ∃ Sim : FESimulator Out,
    Game.Indistinguishable
      (fun B n => ProbComp.eval (feSimRealExperiment E F B n))
      (fun B n => ProbComp.eval (feSimIdealExperiment F Sim B n))
      (SelectiveFESimAdversaryOf.IsPPT encMsg)

/-- Saved stage-0 state carried by `SelectiveFEAdversaryOf.toSimAdversary`. -/
structure SelectiveToSimState₀ (Msg State₀ : Type) where
  /-- Committed challenge message pair. -/
  pair : MessagePair Msg
  /-- Underlying adversary's stage-0 state. -/
  inner : State₀

/-- Bit-string encoding of `SelectiveToSimState₀`. -/
enc_structure encSelectiveToSimState₀ (Msg : Type) (State₀ : Type)
    (encMsg : Msg ↪ List Bool) (encState₀ : State₀ ↪ List Bool) :
    SelectiveToSimState₀ Msg State₀ where
  pair : (encMessagePair encMsg),
  inner : encState₀

/-- Saved stage-1 state carried by `SelectiveFEAdversaryOf.toSimAdversary`. -/
structure SelectiveToSimState₁ (Msg State₁ : Type) where
  /-- Committed challenge message pair. -/
  pair : MessagePair Msg
  /-- `some st₁` when challenge admissibility held, `none` otherwise. -/
  inner? : Option State₁

/-- Bit-string encoding of `SelectiveToSimState₁`. -/
enc_structure encSelectiveToSimState₁ (Msg : Type) (State₁ : Type)
    (encMsg : Msg ↪ List Bool) (encState₁ : State₁ ↪ List Bool) :
    SelectiveToSimState₁ Msg State₁ where
  pair : (encMessagePair encMsg),
  inner? : (encOption encState₁)

/-- Stateless admissible-query filter forwarding `req` to the external key oracle iff `(F n).eval
req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁`, and otherwise returning `[]` without querying. -/
@[expose] def feAdmissibleFilterHandler {Msg Out : Type} [DecidableEq Out]
    (F : WordFunctionality Msg Out) (n : ℕ) (pair : MessagePair Msg)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  if decide ((F n).eval req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁) then
    ProbOracleComp.query req
  else
    pure []

/-- Reduction turning a selective IND-CPA adversary `A` and bit `bit` into a single-message
simulation adversary `A.toSimAdversary valid encMsg F bit`. -/
@[expose] def SelectiveFEAdversaryOf.toSimAdversary {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (F : WordFunctionality Msg Out) (A : SelectiveFEAdversaryOf Msg) (bit : Bool) :
    SelectiveFESimAdversaryOf Msg where
  State₀ := SelectiveToSimState₀ Msg A.State₀
  encState₀ := encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀
  State₁ := SelectiveToSimState₁ Msg A.State₁
  encState₁ := encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁
  commit n := (fun out => (out.1.select bit, ⟨out.1, out.2⟩)) <$> A.commit n
  preQuery n st₀ mpk skNull :=
    if valid n mpk st₀.pair.msg₀ st₀.pair.msg₁ &&
        decide ((F n).eval (F n).null st₀.pair.msg₀ = (F n).eval (F n).null st₀.pair.msg₁) then
      (fun st₁ => ⟨st₀.pair, some st₁⟩) <$>
        ProbOracleComp.simulate (feAdmissibleFilterHandler F n st₀.pair)
          (A.preQuery n st₀.inner mpk skNull)
    else
      pure ⟨st₀.pair, none⟩
  guess n st₁ ct :=
    match st₁.inner? with
    | some inner =>
      ProbOracleComp.simulate (feAdmissibleFilterHandler F n st₁.pair)
        (A.guess n inner ct)
    | none => pure false

private theorem run_simulate_filter {Msg Out α : Type} [DecidableEq Out]
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (n : ℕ) (msk : List Bool)
    (pair : MessagePair Msg) (p : FunctionOracleComp Unit α) :
    (ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).run
        (fun req => (E n).keyGen msk req.2) =
      p.run (feSelectiveKeyOracle E F n msk pair) := by
  rw [ProbOracleComp.run_simulate]
  congr 1; funext req
  unfold feAdmissibleFilterHandler feSelectiveKeyOracle
  split_ifs <;> simp

/-- In the real simulation experiment, `A.toSimAdversary` reproduces `feSelectiveExperiment`
identically. -/
theorem eval_feSimRealExperiment_toSimAdversary {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out)
    (A : SelectiveFEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (feSimRealExperiment E F (A.toSimAdversary valid encMsg F bit) n) =
      ProbComp.eval (feSelectiveExperiment valid E F A bit n) := by
  simp only [feSimRealExperiment, feSelectiveExperiment, SelectiveFEAdversaryOf.toSimAdversary,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨pair, st₀⟩ => congrArg _ (funext fun ⟨mpk, msk⟩ => ?_))
  by_cases hok : (valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁)) = true
  · simp only [hok, ↓reduceIte, ProbOracleComp.run_map, run_simulate_filter,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]

private theorem eval_runState_simulate_filter_congr {Msg Out α : Type} [DecidableEq Out]
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out) (n : ℕ)
    (pair : MessagePair Msg) (p : FunctionOracleComp Unit α) (s : Sim.SimState) :
    ProbComp.eval (((ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).runState
        (fun req st => Sim.simKey n req.2 ((F n).eval req.2 pair.msg₀) st)).run s) =
      ProbComp.eval (((ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).runState
        (fun req st => Sim.simKey n req.2 ((F n).eval req.2 pair.msg₁) st)).run s) := by
  simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 1; funext req st
  unfold feAdmissibleFilterHandler
  split_ifs with heq
  · simp only [decide_eq_true_eq] at heq; simp [heq]
  · simp

/-- In the ideal simulation experiment, `A.toSimAdversary` yields the exact same output distribution
for `bit = false` and `bit = true` for every simulator `Sim`. -/
theorem eval_feSimIdealExperiment_toSimAdversary_false_eq_true {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    ProbComp.eval (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F false) n) =
      ProbComp.eval (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F true) n) := by
  simp only [feSimIdealExperiment, SelectiveFEAdversaryOf.toSimAdversary, MessagePair.select_false,
    MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨pair, st₀⟩ => congrArg _ (funext fun ⟨mpk, skNull, simSt₀⟩ => ?_))
  by_cases hok : (valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁)) = true
  · have hnull : (F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁ :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
    simp only [hok, ↓reduceIte, ProbOracleComp.runState_map, StateT.run_map, ProbComp.eval_map]
    rw [hnull,
      eval_runState_simulate_filter_congr F Sim n pair (A.preQuery n st₀ mpk skNull) simSt₀]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ⟨st₁, simSt₁⟩ => congrArg _ (funext fun ⟨ct, simSt₂⟩ => ?_))
    rw [eval_runState_simulate_filter_congr F Sim n pair (A.guess n st₁ ct) simSt₂]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

/-- **Concrete `SIM → IND-CPA` advantage bound**: for any selective FE adversary `A` and any
simulator `Sim`, the selective IND-CPA advantage of `A` is bounded by the sum of the simulation
advantages of `A.toSimAdversary ... false` and `A.toSimAdversary ... true`. -/
theorem advantage_feSelectiveExperiment_le_sim {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    Experiment.advantage (feSelectiveExperiment valid E F A false n)
        (feSelectiveExperiment valid E F A true n) ≤
      Experiment.advantage (feSimRealExperiment E F (A.toSimAdversary valid encMsg F false) n)
          (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F false) n) +
        Experiment.advantage (feSimRealExperiment E F (A.toSimAdversary valid encMsg F true) n)
          (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F true) n) := by
  simp only [Experiment.advantage]
  rw [← eval_feSimRealExperiment_toSimAdversary valid encMsg E F A false n,
    ← eval_feSimRealExperiment_toSimAdversary valid encMsg E F A true n]
  game_trans using [le_rfl,
    eval_feSimIdealExperiment_toSimAdversary_false_eq_true valid encMsg F Sim A n, le_rfl]

/-- Input record for testing functionality agreement on a challenge pair: `(n, fnWord, pair)`. -/
structure FEAgreementInput (Msg : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Function identifier word. -/
  fnWord : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `FEAgreementInput Msg`. -/
enc_structure encFEAgreementInput (Msg : Type) (encMsg : Msg ↪ List Bool) :
    FEAgreementInput Msg where
  secParam : encUnary,
  fnWord : encBits,
  pair : (encMessagePair encMsg)

/-- Input record for testing selective challenge validity: `(n, mpk, pair)`. -/
structure FEValidInput (Msg : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Master public key word. -/
  mpk : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `FEValidInput Msg`. -/
enc_structure encFEValidInput (Msg : Type) (encMsg : Msg ↪ List Bool) :
    FEValidInput Msg where
  secParam : encUnary,
  mpk : encBits,
  pair : (encMessagePair encMsg)

private theorem isOraclePPTOn_simulate_feAdmissibleFilter {Msg Out α β : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {F : WordFunctionality Msg Out}
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool)
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encIn encOut prog)
    {sec : α → ℕ} {pair : α → MessagePair Msg}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair encMsg)) :
    IsOraclePPTOn encIn encOut
      (fun a =>
        ProbOracleComp.simulate (feAdmissibleFilterHandler F (sec a) (pair a)) (prog a)) := by
  let encReq := encProd encIn (encProd encUnit encBits)
  have hfnW : ComputableInPolyTime (fun p : α × (Unit × List Bool) => p.2.2) encReq encBits :=
    (ComputableInPolyTime.snd encUnit encBits).comp (ComputableInPolyTime.snd encIn _)
  have hvalid : ComputableInPolyTime
      (fun p : α × (Unit × List Bool) =>
        decide ((F (sec p.1)).eval p.2.2 (pair p.1).msg₀ =
          (F (sec p.1)).eval p.2.2 (pair p.1).msg₁)) encReq encBool :=
    hevalEq.comp (encFEAgreementInput_mk_polyTime Msg encMsg
      (hsec.comp (ComputableInPolyTime.fst encIn _)) hfnW
      (hpair.comp (ComputableInPolyTime.fst encIn _)))
  have hencode : ComputableInPolyTime (fun p : α × (Unit × List Bool) => p.2)
      encReq (encProd encUnit encBits) := ComputableInPolyTime.snd encIn _
  exact (hprog.simulate_guardedQueries (operationEncoding := encUnit) hvalid hencode).congr
    fun _ _ _ _ => rfl

/-- Uniform strict (oracle) PPT certificate for `SelectiveFEAdversaryOf.toSimAdversary`. -/
theorem isPPT_selectiveToSimAdversary {Msg Out : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {F : WordFunctionality Msg Out}
    (hvalid : ComputableInPolyTime
      (fun x : FEValidInput Msg => valid x.secParam x.mpk x.pair.msg₀ x.pair.msg₁)
      (encFEValidInput Msg encMsg) encBool)
    (hnull : ComputableInPolyTime (fun n => (F n).null) encUnary encBits)
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool)
    {A : SelectiveFEAdversaryOf Msg} (hA : A.IsPPT encMsg) (bit : Bool) :
    (A.toSimAdversary valid encMsg F bit).IsPPT encMsg where
  commit := by
    have hsel : ComputableInPolyTime (fun p : MessagePair Msg × A.State₀ =>
        (p.1.select bit, (⟨p.1, p.2⟩ : SelectiveToSimState₀ Msg A.State₀)))
        (encProd (encMessagePair encMsg) A.encState₀)
        (encProd encMsg (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀)) := by
      have hst : ComputableInPolyTime (fun p : MessagePair Msg × A.State₀ =>
          (⟨p.1, p.2⟩ : SelectiveToSimState₀ Msg A.State₀))
          (encProd (encMessagePair encMsg) A.encState₀)
          (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀) := by fun_prop
      cases bit
      · exact (encMessagePair_msg₀_polyTime (ComputableInPolyTime.fst _ _)).prod hst
      · exact (encMessagePair_msg₁_polyTime (ComputableInPolyTime.fst _ _)).prod hst
    exact hA.commit.map hsel
  preQuery := by
    have hsec : ComputableInPolyTime
        (fun x : FESelectivePreInput (SelectiveToSimState₀ Msg A.State₀) => x.secParam)
        (encFESelectivePreInput _ (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀))
        encUnary := by fun_prop
    have hpair : ComputableInPolyTime
        (fun x : FESelectivePreInput (SelectiveToSimState₀ Msg A.State₀) => x.state₀.pair)
        (encFESelectivePreInput _ (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀))
        (encMessagePair encMsg) := by fun_prop
    have hpreRaw : IsOraclePPTOn (Operation := Unit)
        (encFESelectivePreInput _ (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀))
        A.encState₁ (fun x => A.preQuery x.secParam x.state₀.inner x.mpk x.skNull) :=
      hA.preQuery.preprocess
        (prepare := fun x : FESelectivePreInput (SelectiveToSimState₀ Msg A.State₀) =>
          ⟨x.secParam, x.state₀.inner, x.mpk, x.skNull⟩) (by fun_prop)
    have hsim := isOraclePPTOn_simulate_feAdmissibleFilter hevalEq hpreRaw hsec hpair
    have hok : ComputableInPolyTime _
        (encFESelectivePreInput _ (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀))
        encBool :=
      (hvalid.comp (encFEValidInput_mk_polyTime Msg encMsg hsec
        (encFESelectivePreInput_mpk_polyTime _ _ .id') hpair)).bool_and'
        (hevalEq.comp (encFEAgreementInput_mk_polyTime Msg encMsg hsec (hnull.comp hsec) hpair))
    have hbranch := hsim.map_with (f := fun x st₁ =>
      (⟨x.state₀.pair, some st₁⟩ : SelectiveToSimState₁ Msg A.State₁)) (by fun_prop)
    have hnone : IsOraclePPTOn (Operation := Unit)
        (encFESelectivePreInput _ (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀))
        (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁)
        (fun x => pure ⟨x.state₀.pair, none⟩) := by realize_ppt
    exact (IsOraclePPTOn.cond hok hbranch hnone).congr fun _ _ _ _ => rfl
  guess := by
    have hguessRaw : IsOraclePPTOn (Operation := Unit)
        (encProd (encFEGuessInput _ (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁))
          A.encState₁) encBool (fun p => A.guess p.1.secParam p.2 p.1.ct) :=
      hA.guess.preprocess
        (prepare := fun p : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) × A.State₁ =>
          ⟨p.1.secParam, p.2, p.1.ct⟩) (by fun_prop)
    have hsecG : ComputableInPolyTime
        (fun p : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) × A.State₁ => p.1.secParam)
        (encProd (encFEGuessInput _ (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁))
          A.encState₁) encUnary := by fun_prop
    have hpairG : ComputableInPolyTime
        (fun p : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) × A.State₁ => p.1.state.pair)
        (encProd (encFEGuessInput _ (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁))
          A.encState₁) (encMessagePair encMsg) := by fun_prop
    have hsim := isOraclePPTOn_simulate_feAdmissibleFilter hevalEq hguessRaw hsecG hpairG
    have hopt : IsOraclePPTOn (Operation := Unit)
        (encFEGuessInput _ (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁)) encBool
        (fun x => x.state.inner?.elim (pure false) fun inner =>
          ProbOracleComp.simulate (feAdmissibleFilterHandler F x.secParam x.state.pair)
            (A.guess x.secParam inner x.ct)) :=
      IsOraclePPTOn.optionElim
        (opt := fun x : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) => x.state.inner?)
        (by fun_prop) (by realize_ppt) hsim
    exact hopt.congr fun x _ _ _ => by
      cases h : x.state.inner? <;> simp [SelectiveFEAdversaryOf.toSimAdversary, h]

/-- Original implication step: single-message selective simulation security (`FESelectiveSimSecure`)
implies selective IND-CPA security (`FESelectiveINDCPA`) whenever challenge validity, the null
function identifier, and functionality-equality tests are polynomial-time computable. -/
theorem FESelectiveSimSecure.feSelectiveINDCPA {Msg Out : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {E : WordFE Msg Out} {F : WordFunctionality Msg Out}
    (hsim : FESelectiveSimSecure encMsg E F)
    (hvalid : ComputableInPolyTime
      (fun x : FEValidInput Msg => valid x.secParam x.mpk x.pair.msg₀ x.pair.msg₁)
      (encFEValidInput Msg encMsg) encBool)
    (hnull : ComputableInPolyTime (fun n => (F n).null) encUnary encBits)
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool) :
    FESelectiveINDCPA valid encMsg E F := by
  obtain ⟨Sim, hSim⟩ := hsim
  intro A hA
  have h₀ := hSim _ (isPPT_selectiveToSimAdversary hvalid hnull hevalEq hA false)
  have h₁ := hSim _ (isPPT_selectiveToSimAdversary hvalid hnull hevalEq hA true)
  negligible using fun n => advantage_feSelectiveExperiment_le_sim valid encMsg E F Sim A n

/-! ### Inner-Product Functional Encryption (`IPFE`) over `PrimeOrderGroupFamily` -/

/-- Master public key of DDH-based Inner-Product Functional Encryption: public group description
`desc`, vector dimension `dim` (unary), and encoded elements `[s₀ • g, …, s_{ℓ-1} • g]`. -/
structure IPFEMpk (F : PrimeOrderGroupFamily) where
  /-- Public group parameters selecting the prime-order group. -/
  desc : F.Desc
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Encoded public-key group elements `[s₀ • g, …, s_{ℓ-1} • g]`. -/
  pkWords : List (List Bool)

/-- Bit-string encoding of `IPFEMpk F` with `dim` in unary (`encUnary`). -/
enc_structure encIPFEMpk (F : PrimeOrderGroupFamily) : IPFEMpk F where
  desc : F.encDesc,
  dim : encUnary,
  pkWords : (encList encBits)

/-- Master secret key of DDH-based IPFE: dimension `dim` and secret exponent vector `skExps`. -/
structure IPFEMsk where
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Secret exponent vector `[s₀, …, s_{ℓ-1}]`. -/
  skExps : List ℕ

/-- Bit-string encoding of `IPFEMsk` with `dim` in unary and `skExps` in binary. -/
enc_structure encIPFEMsk : IPFEMsk where
  dim : encUnary,
  skExps : (encList encNat)

/-- Function secret key of DDH-based IPFE: weight vector `vec = y` paired with `⟨y, s⟩ mod q`. -/
structure IPFESk where
  /-- Weight vector `y` of length `ℓ`. -/
  vec : List ℕ
  /-- Inner-product scalar `⟨y, s⟩ mod q`. -/
  skScalar : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPFESk`. -/
enc_structure encIPFESk : IPFESk where
  vec : (encList encNat),
  skScalar : encNat

/-- Ciphertext of DDH-based IPFE: ephemeral `c0Word = r • g` and coordinate ciphertexts `cWords`. -/
structure IPFECiphertext where
  /-- Ephemeral element `r • g`. -/
  c0Word : List Bool
  /-- Coordinate ciphertexts `[r • mpk_i + x_i • g]`. -/
  cWords : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `IPFECiphertext`. -/
enc_structure encIPFECiphertext : IPFECiphertext where
  c0Word : encBits,
  cWords : (encList encBits)

/-- Decode a canonical `List ℕ` vector word of exact length `ℓ`. -/
@[expose] def decodeIPFEVec (ℓ : ℕ) (w : List Bool) : Option (List ℕ) :=
  ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode w).elim none fun v =>
    if decide (v.length = ℓ) then some v else none

/-- Characterization of `decodeIPFEVec ℓ w = some v`. -/
@[scoped grind =]
theorem decodeIPFEVec_eq_some_iff {ℓ : ℕ} {w : List Bool} {v : List ℕ} :
    decodeIPFEVec ℓ w = some v ↔ encList encNat v = w ∧ v.length = ℓ := by
  let dec : PartialDecoder (encList encNat) :=
    PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)
  change (dec.decode w).elim none (fun u => if decide (u.length = ℓ) then some u else none) =
    some v ↔ _
  cases h : dec.decode w with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff, not_and]
    intro heq; rw [dec.decode_eq_none_iff] at h; exact (h ⟨v, heq⟩).elim
  | some u =>
    have hu : encList encNat u = w := (dec.decode_eq_some_iff w u).mp h
    simp only [Option.elim_some]
    split_ifs with hlen
    · simp only [decide_eq_true_eq] at hlen
      exact ⟨fun hv => by cases hv; exact ⟨hu, hlen⟩,
        fun ⟨hw, _⟩ => congrArg some ((encList encNat).injective (hu.trans hw.symm))⟩
    · simp only [false_iff]; rintro ⟨hw, hvl⟩
      have hueq : u = v := (encList encNat).injective (hu.trans hw.symm)
      exact hlen (decide_eq_true (hueq ▸ hvl))

/-- Round-trip of `decodeIPFEVec` on a valid vector of length `ℓ`. -/
@[simp, scoped grind =]
theorem decodeIPFEVec_encList {ℓ : ℕ} {v : List ℕ} (hv : v.length = ℓ) :
    decodeIPFEVec ℓ (encList encNat v) = some v :=
  decodeIPFEVec_eq_some_iff.mpr ⟨rfl, hv⟩

/-- `decodeIPFEVec` is computable in polynomial time (unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_decodeIPFEVec {γ : Type} {encIn : γ ↪ List Bool}
    {ℓ : γ → ℕ} {w : γ → List Bool}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeIPFEVec (ℓ a) (w a))
      encIn (encSilentOption (encList encNat)) := by
  have hdec := (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).computable.comp hw
  have hlen : ComputableInPolyTime (fun p : γ × List ℕ => p.2.length)
      (encProd encIn (encList encNat)) encUnary := by fun_prop
  have hℓp : ComputableInPolyTime (fun p : γ × List ℕ => ℓ p.1)
      (encProd encIn (encList encNat)) encUnary := hℓ.comp (ComputableInPolyTime.fst encIn _)
  have hcond : ComputableInPolyTime (fun p : γ × List ℕ => decide (p.2.length = ℓ p.1))
      (encProd encIn (encList encNat)) encBool :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.unary_le' hlen hℓp).bool_and'
        (ComputableInPolyTime.unary_le' hℓp hlen)) fun p =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp; omega))
  unfold decodeIPFEVec
  exact hdec.optionElimWithInput (.const none)
    (ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome (encList encNat)).comp (by fun_prop)) (.const none))

private theorem length_of_mem_support_replicate {α : Type} {k : ℕ} {p : ProbComp α} {l : List α}
    (hl : l ∈ (ProbComp.eval (OracleComp.replicate k p)).support) : l.length = k :=
  ((ProbComp.mem_support_replicate_iff k p l).mp hl).1

/-- Deterministic IPFE public-key construction from group parameters `d`, dimension `ℓ`, and secret
exponent list `skExps`. -/
@[expose] def ipfeMpkOf (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (skExps : List ℕ) : IPFEMpk F where
  desc := d
  dim := ℓ
  pkWords := skExps.map fun s => F.smul (d, s, F.encode d (F.generator d))

/-- `ipfeMpkOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeMpkOf (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {ℓ : γ → ℕ} {s : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeMpkOf F (d a) (ℓ a) (s a)) encIn (encIPFEMpk F) := by
  have hstep : ComputableInPolyTime
      (fun p : F.Desc × ℕ => F.smul (p.1, p.2, F.encode p.1 (F.generator p.1)))
      (encProd F.encDesc encNat) encBits := by realize_ppt
  exact encIPFEMpk_mk_polyTime F hd hℓ (ComputableInPolyTime.mapWith hstep hd hs)

/-- Strict-PPT IPFE setup sampling `ℓ` exponents via `F.sampleExp (n + ℓ) d` (total statistical
distance at most `1 / 2 ^ n` from exact uniform on `Fin ℓ → ZMod q`). -/
@[expose] noncomputable def ipfeSetup (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    ProbComp (IPFEMpk F × IPFEMsk) := do
  let skExps ← OracleComp.replicate ℓ (F.sampleExp (n + ℓ) d)
  return (ipfeMpkOf F d ℓ skExps, ⟨ℓ, skExps⟩)

/-- `ipfeSetup` is uniform strict PPT. -/
theorem isPPTOn_ipfeSetup (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ℓ n : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn (encProd (encIPFEMpk F) encIPFEMsk)
      (fun a => ipfeSetup F (d a) (ℓ a) (n a)) :=
  (((F.isPPTOn_sampleExp (hn.unary_add' hℓ) hd).replicate hℓ).map_with
    (f := fun a s => (ipfeMpkOf F (d a) (ℓ a) s, (⟨ℓ a, s⟩ : IPFEMsk))) (by fun_prop)).congr
    fun _ => by simp [ipfeSetup, bind_pure_comp]

/-- Deterministic IPFE key generation returning `⟨y, dotProductNat (F.order d) y msk.skExps⟩`. -/
@[expose] def ipfeKeyGen (F : PrimeOrderGroupFamily) (d : F.Desc) (msk : IPFEMsk)
    (y : List ℕ) : IPFESk where
  vec := y
  skScalar := PrimeOrderGroupFamily.dotProductNat (F.order d) y msk.skExps

/-- `ipfeKeyGen` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeKeyGen (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {msk : γ → IPFEMsk} {y : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hmsk : ComputableInPolyTime msk encIn encIPFEMsk)
    (hy : ComputableInPolyTime y encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeKeyGen F (d a) (msk a) (y a)) encIn encIPFESk :=
  encIPFESk_mk_polyTime hy (F.computableInPolyTime_dotProductNat hd hy (by fun_prop))

/-- Deterministic IPFE encryption given randomness `r`: `c0 = r • g`,
`c_i = r • mpk_i + x_i • g`. -/
@[expose] def ipfeEncryptWith (F : PrimeOrderGroupFamily) (mpk : IPFEMpk F)
    (x : List ℕ) (r : ℕ) : IPFECiphertext where
  c0Word := F.smul (mpk.desc, r, F.encode mpk.desc (F.generator mpk.desc))
  cWords := (mpk.pkWords.zip x).map fun p =>
    F.add (mpk.desc, F.smul (mpk.desc, r, p.1),
      F.smul (mpk.desc, p.2, F.encode mpk.desc (F.generator mpk.desc)))

/-- `ipfeEncryptWith` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeEncryptWith (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {mpk : γ → IPFEMpk F} {x : γ → List ℕ} {r : γ → ℕ}
    (hmpk : ComputableInPolyTime mpk encIn (encIPFEMpk F))
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => ipfeEncryptWith F (mpk a) (x a) (r a))
      encIn encIPFECiphertext := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × ℕ) × (List Bool × ℕ) =>
        F.add (p.1.1, F.smul (p.1.1, p.1.2, p.2.1),
          F.smul (p.1.1, p.2.2, F.encode p.1.1 (F.generator p.1.1))))
      (encProd (encProd F.encDesc encNat) (encProd encBits encNat)) encBits := by realize_ppt
  have hdesc : ComputableInPolyTime (fun a => (mpk a).desc) encIn F.encDesc := by fun_prop
  have hzip : ComputableInPolyTime (fun a => (mpk a).pkWords.zip (x a)) encIn
      (encList (encProd encBits encNat)) := by realize_ppt
  have hc0 : ComputableInPolyTime
      (fun a => F.smul ((mpk a).desc, r a, F.encode (mpk a).desc (F.generator (mpk a).desc)))
      encIn encBits :=
    F.computableInPolyTime_smul_comp hdesc hr (F.computableInPolyTime_encode_generator hdesc)
  exact encIPFECiphertext_mk_polyTime hc0
    (ComputableInPolyTime.mapWith hstep (hdesc.prod hr) hzip)

/-- Strict-PPT IPFE encryption sampling `r ← F.sampleExp n mpk.desc`. -/
@[expose] noncomputable def ipfeEncrypt (F : PrimeOrderGroupFamily) (n : ℕ)
    (mpk : IPFEMpk F) (x : List ℕ) : ProbComp IPFECiphertext := do
  let r ← F.sampleExp n mpk.desc
  return ipfeEncryptWith F mpk x r

/-- `ipfeEncrypt` is uniform strict PPT. -/
theorem isPPTOn_ipfeEncrypt (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {mpk : γ → IPFEMpk F} {x : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hmpk : ComputableInPolyTime mpk encIn (encIPFEMpk F))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    IsPPTOn encIn encIPFECiphertext (fun a => ipfeEncrypt F (n a) (mpk a) (x a)) :=
  ((F.isPPTOn_sampleExp hn (encIPFEMpk_desc_polyTime F hmpk)).map_with
    (f := fun a r => ipfeEncryptWith F (mpk a) (x a) r) (by fun_prop)).congr
    fun _ => by simp [ipfeEncrypt, bind_pure_comp]

/-- Deterministic word-level IPFE decryption recovering `F.encode d (⟨y, x⟩ • g)` via
`cappedAddFold` and `wordSub`, unconditionally polynomial-time on all inputs. -/
@[expose] noncomputable def ipfeDecryptWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (sk : IPFESk) (ct : IPFECiphertext) : List Bool :=
  let terms := (sk.vec.zip ct.cWords).map fun p => F.smul (d, p.1, p.2)
  let acc := F.cappedAddFold (F.elemLenBound d) d (F.encode d 0) terms
  F.wordSub d acc (F.smul (d, sk.skScalar, ct.c0Word))

/-- `ipfeDecryptWord` is computable in polynomial time on all inputs. -/
@[fun_prop] theorem computableInPolyTime_ipfeDecryptWord (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {sk : γ → IPFESk} {ct : γ → IPFECiphertext}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encIPFESk)
    (hct : ComputableInPolyTime ct encIn encIPFECiphertext) :
    ComputableInPolyTime (fun a => ipfeDecryptWord F (d a) (sk a) (ct a)) encIn encBits := by
  have hstep : ComputableInPolyTime (fun p : F.Desc × (ℕ × List Bool) =>
      F.smul (p.1, p.2.1, p.2.2))
      (encProd F.encDesc (encProd encNat encBits)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => (sk a).vec.zip (ct a).cWords) encIn
      (encList (encProd encNat encBits)) := by realize_ppt
  have hterms := ComputableInPolyTime.mapWith hstep hd hzip
  have hacc := F.computableInPolyTime_cappedAddFold (F.computableInPolyTime_elemLenBound hd) hd
    (F.computableInPolyTime_encode_zero hd) hterms
  unfold ipfeDecryptWord
  exact F.computableInPolyTime_wordSub hd hacc
    (F.computableInPolyTime_smul_comp hd (by fun_prop) (by fun_prop))

private theorem ipfe_sum_identity (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) :
    ∀ (s x y : List ℕ), s.length = x.length → x.length = y.length →
      (((y.zip ((s.zip x).map fun p =>
          ((r : ZMod (F.order d)) * (p.1 : ZMod (F.order d)) + (p.2 : ZMod (F.order d))) •
            F.generator d)).map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) =
        (((r : ZMod (F.order d)) *
            ((y.zip s).map fun p => (p.1 : ZMod (F.order d)) * (p.2 : ZMod (F.order d))).sum +
          ((y.zip x).map fun p => (p.1 : ZMod (F.order d)) * (p.2 : ZMod (F.order d))).sum) •
          F.generator d)
  | [], [], [], _, _ => by simp
  | s₀ :: ss, x₀ :: xs, y₀ :: ys, hsx, hxy => by
    simp only [List.length_cons, Nat.succ.injEq] at hsx hxy
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, smul_smul,
      ipfe_sum_identity F d r ss xs ys hsx hxy, ← add_smul]
    congr 1; ring

private theorem zip_map_left {α β γ : Type} (f : α → γ) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.map f).zip l₂ = (l₁.zip l₂).map fun p => (f p.1, p.2)
  | [], _ | _ :: _, [] => by simp
  | _ :: xs, _ :: ys => by simp [zip_map_left f xs ys]

private theorem zip_map_right {α β γ : Type} (f : β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.zip (l₂.map f) = (l₁.zip l₂).map fun p => (p.1, f p.2)
  | [], _ | _ :: _, [] => by simp
  | _ :: xs, _ :: ys => by simp [zip_map_right f xs ys]

/-- **Exact algebraic correctness of DDH-IPFE**: for every secret vector `s`, message `x`, query
vector `y` of common length `ℓ`, and randomness `r`, `ipfeDecryptWord` recovers
`F.encode d (⟨y, x⟩ • g)`. -/
theorem ipfeDecryptWord_ipfeEncryptWith (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {s x y : List ℕ} (hs : s.length = ℓ) (hx : x.length = ℓ) (hy : y.length = ℓ) (r : ℕ) :
    ipfeDecryptWord F d (ipfeKeyGen F d ⟨ℓ, s⟩ y)
        (ipfeEncryptWith F (ipfeMpkOf F d ℓ s) x r) =
      F.encode d ((PrimeOrderGroupFamily.dotProductNat (F.order d) y x : ZMod (F.order d)) •
        F.generator d) := by
  let elems : List (F.Carrier d) :=
    (s.zip x).map fun p =>
      ((r : ZMod (F.order d)) * (p.1 : ZMod (F.order d)) + (p.2 : ZMod (F.order d))) •
        F.generator d
  have hcWords : (ipfeEncryptWith F (ipfeMpkOf F d ℓ s) x r).cWords = elems.map (F.encode d) := by
    simp only [ipfeEncryptWith, ipfeMpkOf, elems, zip_map_left, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, F.smul_encode, F.add_encode, smul_smul, ← add_smul]
  have hterms : (y.zip (ipfeEncryptWith F (ipfeMpkOf F d ℓ s) x r).cWords).map
      (fun p => F.smul (d, p.1, p.2)) =
      ((y.zip elems).map fun p => (p.1 : ZMod (F.order d)) • p.2).map (F.encode d) := by
    rw [hcWords, zip_map_right, List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, F.smul_encode]
  unfold ipfeDecryptWord
  simp only [ipfeKeyGen, hterms]
  rw [F.cappedAddFold_eq_encode (F.elemLenBound d) d (F.length_encode_le_elemLenBound d) 0,
    zero_add, ipfe_sum_identity F d r s x y (hs.trans hx.symm) (hx.trans hy.symm)]
  simp only [ipfeEncryptWith, ipfeMpkOf, F.smul_encode, F.wordSub_encode, smul_smul, ← sub_smul,
    PrimeOrderGroupFamily.dotProductNat_cast]
  congr 2; ring

/-- Inner-product functionality for `F` at group parameters `d` and dimension `ℓ`: the null
identifier is the zero vector `List.replicate ℓ 0`, and any vector `y` of length `ℓ` maps `x` of
length `ℓ` to `some (F.encode d (⟨y, x⟩ • g))`. -/
@[expose] def ipfeFunctionality (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) :
    FE.Functionality (List ℕ) (List ℕ) (List Bool) where
  eval y x :=
    if y.length == ℓ && x.length == ℓ then
      some (F.encode d ((PrimeOrderGroupFamily.dotProductNat (F.order d) y x :
        ZMod (F.order d)) • F.generator d))
    else
      none
  null := List.replicate ℓ 0

/-- The typed DDH-IPFE scheme bundled as a `Cslib.Crypto.FE` record. -/
@[expose] noncomputable def ipfeFE (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    FE (IPFEMpk F) IPFEMsk (List ℕ) IPFESk (List ℕ) IPFECiphertext (List Bool) where
  setup := ipfeSetup F d ℓ n
  keyGen msk y := pure (ipfeKeyGen F d msk y)
  encrypt mpk x := ipfeEncrypt F n mpk x
  decrypt sk ct := some (ipfeDecryptWord F d sk ct)

/-- **Correctness of `ipfeFE`** for `ipfeFunctionality F d ℓ`. -/
theorem ipfeFE_correct (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    (ipfeFE F d ℓ n).Correct (ipfeFunctionality F d ℓ) := by
  intro keys hkeys y x out hout sk hsk ct hct
  simp only [ipfeFunctionality] at hout
  split_ifs at hout with hlen
  simp only [Bool.and_eq_true, beq_iff_eq] at hlen
  simp only [Option.some.injEq] at hout
  supp_cases hkeys [ipfeFE, ipfeSetup] with ⟨skExps, hrep, rfl⟩
  supp_cases hsk [ipfeFE] with rfl
  supp_cases hct [ipfeFE, ipfeEncrypt] with ⟨r, _, rfl⟩
  simp only [ipfeFE, Option.some.injEq, ← hout]
  exact ipfeDecryptWord_ipfeEncryptWith F d (length_of_mem_support_replicate hrep) hlen.2 hlen.1 r

/-! ### Selective IND-CPA game and ABDP15 DDH reduction for IPFE -/

/-- Guarded key-generation oracle for IPFE selective IND-CPA. -/
@[expose] def ipfeSelectiveKeyOracle (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (skExps : List ℕ) (pair : MessagePair (List ℕ)) (req : Unit × List Bool) :
    ProbComp (List Bool) :=
  (decodeIPFEVec ℓ req.2).elim (pure []) fun y =>
    if decide (PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₀ =
        PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₁) then
      pure (encIPFESk (ipfeKeyGen F d ⟨ℓ, skExps⟩ y))
    else
      pure []

/-- Challenge-pair validity predicate for IPFE at dimension `ℓ`: both messages have length `ℓ`. -/
@[expose] def ipfeValidPair (ℓ : ℕ) (pair : MessagePair (List ℕ)) : Bool :=
  decide (pair.msg₀.length = ℓ) && decide (pair.msg₁.length = ℓ)

/-- Concrete selective IND-CPA game for strict-PPT DDH-IPFE over an arbitrary group setup law
`setup : ℕ → PMF F.Desc` and dimension schedule `ℓ : ℕ → ℕ`. -/
@[expose] noncomputable def ipfeSelectiveGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let (mpk, msk) ← ipfeSetup F d (ℓ n) n
      let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate (ℓ n) 0))
      let oracle := ipfeSelectiveKeyOracle F d (ℓ n) msk.skExps pair
      let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
      let ct ← ipfeEncrypt F n mpk (pair.select bit)
      (A.guess n st₁ (encIPFECiphertext ct)).run oracle
    else
      return false

/-- Asymptotic selective IND-CPA security predicate for strict-PPT DDH-IPFE over `setup` and `ℓ`. -/
@[expose] def IPFESelectiveINDCPA (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (ℓ : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ipfeSelectiveGame F setup ℓ A false n)
    (fun A n => ipfeSelectiveGame F setup ℓ A true n)
    (SelectiveFEAdversaryOf.IsPPT (encList encNat))

/-- Caller state bundled for the ABDP15 DDH-to-IPFE reduction. -/
structure IPFESimCaller (F : PrimeOrderGroupFamily) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Group parameters from the DDH challenge. -/
  desc : F.Desc
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Committed challenge message pair `(x₀, x₁)`. -/
  pair : MessagePair (List ℕ)
  /-- Sampled blinding exponents `β = [β₀, …, β_{ℓ-1}]`. -/
  beta : List ℕ

/-- Bit-string encoding of `IPFESimCaller F`. -/
enc_structure encIPFESimCaller (F : PrimeOrderGroupFamily) : IPFESimCaller F where
  secParam : encUnary,
  desc : F.encDesc,
  dim : encUnary,
  pair : (encMessagePair (encList encNat)),
  beta : (encList encNat)

/-- Difference vector `Δ = (x₁ - x₀) mod q` used in the ABDP15 DDH embedding. -/
@[expose] def ipfeDelta (q : ℕ) (pair : MessagePair (List ℕ)) : List ℕ :=
  PrimeOrderGroupFamily.vecSubMod q pair.msg₁ pair.msg₀

/-- Simulated master public key in the ABDP15 DDH reduction: `mpk_i = Δ_i • u + β_i • g`. -/
@[expose] def ipfeSimMpk (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) (uWord : List Bool)
    (delta beta : List ℕ) : IPFEMpk F where
  desc := d
  dim := ℓ
  pkWords := (delta.zip beta).map fun p =>
    F.add (d, F.smul (d, p.1, uWord), F.smul (d, p.2, F.encode d (F.generator d)))

/-- Simulated challenge ciphertext in the ABDP15 DDH reduction: `ct₀ = v`,
`ct_i = Δ_i • w + β_i • v + x_i • g`. -/
@[expose] def ipfeSimCiphertext (F : PrimeOrderGroupFamily) (d : F.Desc)
    (vWord wWord : List Bool) (delta beta x : List ℕ) : IPFECiphertext where
  c0Word := vWord
  cWords := ((delta.zip beta).zip x).map fun ⟨⟨δ, β⟩, xi⟩ =>
    F.add (d,
      F.add (d, F.smul (d, δ, wWord), F.smul (d, β, vWord)),
      F.smul (d, xi, F.encode d (F.generator d)))

/-- Simulated key-generation oracle answering admissible queries with `⟨y, β⟩ mod q`. -/
@[expose] def ipfeSimKeyOracle (F : PrimeOrderGroupFamily) (c : IPFESimCaller F)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  ipfeSelectiveKeyOracle F c.desc c.dim c.beta c.pair req

/-- Post-sampling body of `ipfeToDDHDistinguisher` for a given `DDHInput`, `pair`, `st₀`, `beta`. -/
@[expose] noncomputable def ipfeSimBody (F : PrimeOrderGroupFamily) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) (pair : MessagePair (List ℕ)) (st₀ : A.State₀)
    (beta : List ℕ) : ProbComp Bool := do
  let delta := ipfeDelta (F.order d) pair
  let mpk := ipfeSimMpk F d ℓ (F.encode d u) delta beta
  let skNull := encIPFESk (ipfeKeyGen F d ⟨ℓ, beta⟩ (List.replicate ℓ 0))
  let oracle := ipfeSimKeyOracle F ⟨n, d, ℓ, pair, beta⟩
  let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
  let ct := ipfeSimCiphertext F d (F.encode d v) (F.encode d w) delta beta (pair.select bit)
  (A.guess n st₁ (encIPFECiphertext ct)).run oracle

/-- **ABDP15 DDH distinguisher reduction** from a selective IPFE adversary `A` and bit `bit`. -/
@[expose] noncomputable def ipfeToDDHDistinguisher (F : PrimeOrderGroupFamily) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let beta ← OracleComp.replicate (ℓ n) (F.sampleExp (n + ℓ n) d)
      ipfeSimBody F (ℓ n) A bit n d u v w pair st₀ beta
    else
      return false

/-! ### Uniform strict-PPT certificate for `ipfeToDDHDistinguisher` -/

@[local fun_prop]
private theorem computableInPolyTime_ipfeValidPair {γ : Type} {encIn : γ ↪ List Bool}
    {ℓ : γ → ℕ} {pair : γ → MessagePair (List ℕ)}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair (encList encNat))) :
    ComputableInPolyTime (fun a => ipfeValidPair (ℓ a) (pair a)) encIn encBool := by
  have heq : ∀ {f : γ → ℕ}, ComputableInPolyTime f encIn encUnary →
      ComputableInPolyTime (fun a => decide (f a = ℓ a)) encIn encBool := fun {f} hf =>
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.unary_le' hf hℓ).bool_and'
        (ComputableInPolyTime.unary_le' hℓ hf)) fun a =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp; omega))
  exact (heq (by fun_prop : ComputableInPolyTime (fun a => (pair a).msg₀.length) encIn encUnary)
    ).bool_and'
    (heq (by fun_prop : ComputableInPolyTime (fun a => (pair a).msg₁.length) encIn encUnary))

@[local fun_prop]
private theorem computableInPolyTime_ipfeDelta (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pair : γ → MessagePair (List ℕ)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair (encList encNat))) :
    ComputableInPolyTime (fun a => ipfeDelta (F.order (d a)) (pair a)) encIn (encList encNat) :=
  PrimeOrderGroupFamily.computableInPolyTime_vecSubMod (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_ipfeSimMpk (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ℓ : γ → ℕ} {uWord : γ → List Bool} {delta beta : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hdelta : ComputableInPolyTime delta encIn (encList encNat))
    (hbeta : ComputableInPolyTime beta encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeSimMpk F (d a) (ℓ a) (uWord a) (delta a) (beta a))
      encIn (encIPFEMpk F) := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × (ℕ × ℕ) =>
        F.add (p.1.1, F.smul (p.1.1, p.2.1, p.1.2),
          F.smul (p.1.1, p.2.2, F.encode p.1.1 (F.generator p.1.1))))
      (encProd (encProd F.encDesc encBits) (encProd encNat encNat)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => (delta a).zip (beta a)) encIn
      (encList (encProd encNat encNat)) := by realize_ppt
  exact encIPFEMpk_mk_polyTime F hd hℓ (ComputableInPolyTime.mapWith hstep (hd.prod hu) hzip)

@[local fun_prop]
private theorem computableInPolyTime_ipfeSimCiphertext (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {vWord wWord : γ → List Bool} {delta beta x : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hv : ComputableInPolyTime vWord encIn encBits)
    (hw : ComputableInPolyTime wWord encIn encBits)
    (hdelta : ComputableInPolyTime delta encIn (encList encNat))
    (hbeta : ComputableInPolyTime beta encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => ipfeSimCiphertext F (d a) (vWord a) (wWord a) (delta a) (beta a) (x a))
      encIn encIPFECiphertext := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool × List Bool) × ((ℕ × ℕ) × ℕ) =>
        F.add (p.1.1,
          F.add (p.1.1, F.smul (p.1.1, p.2.1.1, p.1.2.2), F.smul (p.1.1, p.2.1.2, p.1.2.1)),
          F.smul (p.1.1, p.2.2, F.encode p.1.1 (F.generator p.1.1))))
      (encProd (encProd F.encDesc (encProd encBits encBits))
        (encProd (encProd encNat encNat) encNat)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => ((delta a).zip (beta a)).zip (x a)) encIn
      (encList (encProd (encProd encNat encNat) encNat)) := by realize_ppt
  exact encIPFECiphertext_mk_polyTime hv
    (ComputableInPolyTime.mapWith hstep (hd.prod (hv.prod hw)) hzip)

/-- Bundled post-commit context inside `ipfeToDDHDistinguisher`. -/
structure IPFESimCommit (F : PrimeOrderGroupFamily) (State₀ : Type) where
  /-- DDH challenge input. -/
  ddh : F.DDHInput
  /-- Committed challenge message pair. -/
  pair : MessagePair (List ℕ)
  /-- Adversary state after `commit`. -/
  state₀ : State₀

/-- Bit-string encoding of `IPFESimCommit F State₀`. -/
enc_structure encIPFESimCommit (F : PrimeOrderGroupFamily) (State₀ : Type)
    (encState₀ : State₀ ↪ List Bool) : IPFESimCommit F State₀ where
  ddh : F.encDDHInput,
  pair : (encMessagePair (encList encNat)),
  state₀ : encState₀

/-- Bundled post-sampling context inside `ipfeToDDHDistinguisher`. -/
structure IPFESimCtx (F : PrimeOrderGroupFamily) (State₀ : Type) where
  /-- DDH challenge input. -/
  ddh : F.DDHInput
  /-- Committed challenge message pair. -/
  pair : MessagePair (List ℕ)
  /-- Adversary state after `commit`. -/
  state₀ : State₀
  /-- Sampled mask vector `β`. -/
  beta : List ℕ

/-- Bit-string encoding of `IPFESimCtx F State₀`. -/
enc_structure encIPFESimCtx (F : PrimeOrderGroupFamily) (State₀ : Type)
    (encState₀ : State₀ ↪ List Bool) : IPFESimCtx F State₀ where
  ddh : F.encDDHInput,
  pair : (encMessagePair (encList encNat)),
  state₀ : encState₀,
  beta : (encList encNat)

private theorem isPPTOn_ipfeSimKeyOracle (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd (encIPFESimCaller F) (encProd encUnit encBits)) encBits
      (fun p => ipfeSimKeyOracle F p.1 p.2) := by
  let encP := encProd (encIPFESimCaller F) (encProd encUnit encBits)
  have hcallerP : ComputableInPolyTime (fun p : IPFESimCaller F × (Unit × List Bool) => p.1)
      encP (encIPFESimCaller F) := ComputableInPolyTime.fst _ _
  have hdec := computableInPolyTime_decodeIPFEVec (encIPFESimCaller_dim_polyTime F hcallerP)
    ((ComputableInPolyTime.snd encUnit encBits).comp (ComputableInPolyTime.snd _ _))
  have hcallerQ := hcallerP.comp (ComputableInPolyTime.fst encP (encList encNat))
  have hd := encIPFESimCaller_desc_polyTime F hcallerQ
  have hpair := encIPFESimCaller_pair_polyTime F hcallerQ
  have hy := ComputableInPolyTime.snd encP (encList encNat)
  have hmsk := encIPFEMsk_mk_polyTime (encIPFESimCaller_dim_polyTime F hcallerQ)
    (encIPFESimCaller_beta_polyTime F hcallerQ)
  have hcond := ComputableInPolyTime.decide_eq'
    (F.computableInPolyTime_dotProductNat hd hy (encMessagePair_msg₀_polyTime hpair))
    (F.computableInPolyTime_dotProductNat hd hy (encMessagePair_msg₁_polyTime hpair))
  have hsk : ComputableInPolyTime
      (fun q : (IPFESimCaller F × (Unit × List Bool)) × List ℕ =>
        encIPFESk (ipfeKeyGen F q.1.1.desc ⟨q.1.1.dim, q.1.1.beta⟩ q.2))
      (encProd encP (encList encNat)) encBits :=
    ComputableInPolyTime.of_enc_eq (computableInPolyTime_ipfeKeyGen F hd hmsk hy) fun _ => rfl
  have hdet := hdec.optionElimWithInput
    (body := fun p y =>
      if decide (PrimeOrderGroupFamily.dotProductNat (F.order p.1.desc) y p.1.pair.msg₀ =
          PrimeOrderGroupFamily.dotProductNat (F.order p.1.desc) y p.1.pair.msg₁) then
        encIPFESk (ipfeKeyGen F p.1.desc ⟨p.1.dim, p.1.beta⟩ y) else [])
    (.const []) (ComputableInPolyTime.ite hcond hsk (.const []))
  refine hdet.isPPTOn.congr fun p => ?_
  unfold ipfeSimKeyOracle ipfeSelectiveKeyOracle
  dsimp only [Function.comp_def]
  cases decodeIPFEVec p.1.dim p.2.2 with
  | none => rfl
  | some y => dsimp only [Option.elim_some]; split_ifs <;> rfl

private theorem isPPTOn_ipfeSimPre (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) :
    IsPPTOn (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁ fun c =>
      (A.preQuery c.ddh.secParam c.state₀
        (encIPFEMpk F (ipfeSimMpk F c.ddh.groupParameters (ℓ c.ddh.secParam)
          (F.encode c.ddh.groupParameters c.ddh.leftPublic)
          (ipfeDelta (F.order c.ddh.groupParameters) c.pair) c.beta))
        (encIPFESk (ipfeKeyGen F c.ddh.groupParameters ⟨ℓ c.ddh.secParam, c.beta⟩
          (List.replicate (ℓ c.ddh.secParam) 0)))).run
        (ipfeSimKeyOracle F ⟨c.ddh.secParam, c.ddh.groupParameters, ℓ c.ddh.secParam,
          c.pair, c.beta⟩) := by
  let encC := encIPFESimCtx F A.State₀ A.encState₀
  have hddh := encIPFESimCtx_ddh_polyTime F A.State₀ A.encState₀ .id'
  have hsec := F.encDDHInput_secParam_polyTime hddh
  have hdesc := F.encDDHInput_groupParameters_polyTime hddh
  have hpair := encIPFESimCtx_pair_polyTime F A.State₀ A.encState₀ .id'
  have hbeta := encIPFESimCtx_beta_polyTime F A.State₀ A.encState₀ .id'
  have hcaller := encIPFESimCaller_mk_polyTime F hsec hdesc (hℓ.comp hsec) hpair hbeta
  have hmpkW : ComputableInPolyTime _ encC encBits := ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_ipfeSimMpk F hdesc (hℓ.comp hsec)
      (F.encDDHInput_leftPublic_polyTime hddh)
      (computableInPolyTime_ipfeDelta F hdesc hpair) hbeta) fun _ => rfl
  have hskNull : ComputableInPolyTime _ encC encBits := ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_ipfeKeyGen F hdesc (encIPFEMsk_mk_polyTime (hℓ.comp hsec) hbeta)
      (ComputableInPolyTime.replicate (hℓ.comp hsec) (.const 0))) fun _ => rfl
  exact hA.preQuery.isPPTOn_run (operationEncoding := encUnit)
    (encFESelectivePreInput_mk_polyTime A.State₀ A.encState₀ hsec
      (encIPFESimCtx_state₀_polyTime F A.State₀ A.encState₀ .id') hmpkW hskNull)
    (((isPPTOn_ipfeSimKeyOracle F).preprocess
      (prepare := fun p : IPFESimCtx F A.State₀ × (Unit × List Bool) =>
        (⟨p.1.ddh.secParam, p.1.ddh.groupParameters, ℓ p.1.ddh.secParam, p.1.pair, p.1.beta⟩,
          p.2)) ((hcaller.comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))).congr fun _ => rfl)

private noncomputable def ipfeSimGuessStep (F : PrimeOrderGroupFamily) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (c : IPFESimCtx F A.State₀)
    (st₁ : A.State₁) : ProbComp Bool :=
  (A.guess c.ddh.secParam st₁
    (encIPFECiphertext (ipfeSimCiphertext F c.ddh.groupParameters
      (F.encode c.ddh.groupParameters c.ddh.rightPublic)
      (F.encode c.ddh.groupParameters c.ddh.candidateShared)
      (ipfeDelta (F.order c.ddh.groupParameters) c.pair) c.beta (c.pair.select bit)))).run
    (ipfeSimKeyOracle F ⟨c.ddh.secParam, c.ddh.groupParameters, ℓ c.ddh.secParam,
      c.pair, c.beta⟩)

private theorem isPPTOn_ipfeSimGuess (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) (bit : Bool) :
    IsPPTOn (encProd (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁) encBool
      (fun s => ipfeSimGuessStep F ℓ A bit s.1 s.2) := by
  let encS := encProd (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁
  have hfst := ComputableInPolyTime.fst (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁
  have hddh := (encIPFESimCtx_ddh_polyTime F A.State₀ A.encState₀ .id').comp hfst
  have hsec := F.encDDHInput_secParam_polyTime hddh
  have hdesc := F.encDDHInput_groupParameters_polyTime hddh
  have hpair := (encIPFESimCtx_pair_polyTime F A.State₀ A.encState₀ .id').comp hfst
  have hbeta := (encIPFESimCtx_beta_polyTime F A.State₀ A.encState₀ .id').comp hfst
  have hcaller := encIPFESimCaller_mk_polyTime F hsec hdesc (hℓ.comp hsec) hpair hbeta
  have hsel : ComputableInPolyTime (fun s : IPFESimCtx F A.State₀ × A.State₁ =>
      s.1.pair.select bit) encS (encList encNat) := by
    cases bit
    · exact encMessagePair_msg₀_polyTime hpair
    · exact encMessagePair_msg₁_polyTime hpair
  have hctW : ComputableInPolyTime _ encS encBits := ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_ipfeSimCiphertext F hdesc
      (F.encDDHInput_rightPublic_polyTime hddh) (F.encDDHInput_candidateShared_polyTime hddh)
      (computableInPolyTime_ipfeDelta F hdesc hpair) hbeta hsel) fun _ => rfl
  exact hA.guess.isPPTOn_run (operationEncoding := encUnit)
    (encFEGuessInput_mk_polyTime A.State₁ A.encState₁ hsec (ComputableInPolyTime.snd _ _) hctW)
    (((isPPTOn_ipfeSimKeyOracle F).preprocess
      (prepare := fun p : (IPFESimCtx F A.State₀ × A.State₁) × (Unit × List Bool) =>
        (⟨p.1.1.ddh.secParam, p.1.1.ddh.groupParameters, ℓ p.1.1.ddh.secParam,
          p.1.1.pair, p.1.1.beta⟩, p.2))
      ((hcaller.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))).congr fun _ => rfl)

/-- **Uniform strict-PPT certificate for `ipfeToDDHDistinguisher`**: for any unary polynomial-time
dimension schedule `ℓ` and uniform strict (oracle) PPT selective adversary `A`, the ABDP15 DDH
reduction `ipfeToDDHDistinguisher F ℓ A bit` is uniform strict PPT (`DDHDistinguisher.IsPPT`). -/
theorem isPPT_ipfeToDDHDistinguisher (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) (bit : Bool) :
    (ipfeToDDHDistinguisher F ℓ A bit).IsPPT := by
  let encK := encIPFESimCommit F A.State₀ A.encState₀
  have hcommit : IsPPTOn F.encDDHInput encK fun ddh =>
      (fun p => (⟨ddh, p.1, p.2⟩ : IPFESimCommit F A.State₀)) <$> A.commit ddh.secParam :=
    (hA.commit.preprocess (prepare := fun x : F.DDHInput => x.secParam)
      (F.encDDHInput_secParam_polyTime .id')).map_with
      (f := fun ddh p => (⟨ddh, p.1, p.2⟩ : IPFESimCommit F A.State₀))
      (encIPFESimCommit_mk_polyTime F A.State₀ A.encState₀ (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hddhK := encIPFESimCommit_ddh_polyTime F A.State₀ A.encState₀ .id'
  have hsecK := F.encDDHInput_secParam_polyTime hddhK
  have hrep : IsPPTOn encK (encList encNat) fun k =>
      OracleComp.replicate (ℓ k.ddh.secParam)
        (F.sampleExp (k.ddh.secParam + ℓ k.ddh.secParam) k.ddh.groupParameters) :=
    (F.isPPTOn_sampleExp (hsecK.unary_add' (hℓ.comp hsecK))
      (F.encDDHInput_groupParameters_polyTime hddhK)).replicate (hℓ.comp hsecK)
  have hbody := (((isPPTOn_ipfeSimPre F hℓ hA).bind_with (isPPTOn_ipfeSimGuess F hℓ hA bit)
      ).preprocess
      (prepare := fun p : IPFESimCommit F A.State₀ × List ℕ =>
        (⟨p.1.ddh, p.1.pair, p.1.state₀, p.2⟩ : IPFESimCtx F A.State₀))
      (encIPFESimCtx_mk_polyTime F A.State₀ A.encState₀
        (hddhK.comp (ComputableInPolyTime.fst _ _))
        ((encIPFESimCommit_pair_polyTime F A.State₀ A.encState₀ .id').comp
          (ComputableInPolyTime.fst _ _))
        ((encIPFESimCommit_state₀_polyTime F A.State₀ A.encState₀ .id').comp
          (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))).congr (fun (p : IPFESimCommit F A.State₀ × List ℕ) =>
          (rfl : _ = ProbComp.eval (ipfeSimBody F (ℓ p.1.ddh.secParam) A bit p.1.ddh.secParam
            p.1.ddh.groupParameters p.1.ddh.leftPublic p.1.ddh.rightPublic
            p.1.ddh.candidateShared p.1.pair p.1.state₀ p.2)))
  have hstep := hrep.bind_with
    (second := fun k beta => ipfeSimBody F (ℓ k.ddh.secParam) A bit k.ddh.secParam
      k.ddh.groupParameters k.ddh.leftPublic k.ddh.rightPublic k.ddh.candidateShared
      k.pair k.state₀ beta) hbody
  have hvalidK := computableInPolyTime_ipfeValidPair (hℓ.comp hsecK)
    (encIPFESimCommit_pair_polyTime F A.State₀ A.encState₀ .id')
  exact (hcommit.bind (IsPPTOn.cond hvalidK hstep
    (ComputableInPolyTime.const false).isPPTOn)).congr
    fun _ => by simp [ipfeToDDHDistinguisher, map_eq_bind_pure_comp]

/-! ### Exact algebraic identities and security proof for ABDP15 DDH-IPFE -/

private def ipfeDeltaFin {q ℓ : ℕ} (pair : MessagePair (List ℕ))
    (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ) : Fin ℓ → ZMod q :=
  fun i => (pair.msg₁[i.val]'(h₁ ▸ i.isLt) : ZMod q) - (pair.msg₀[i.val]'(h₀ ▸ i.isLt) : ZMod q)

private theorem ipfeSimMpk_eq_ipfeMpkOf (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) :
    ipfeSimMpk F d ℓ (F.encode d (a • F.generator d)) (ipfeDelta (F.order d) pair)
        (List.ofFn fun i => (β i).val) =
      ipfeMpkOf F d ℓ
        (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) := by
  unfold ipfeSimMpk ipfeMpkOf ipfeDelta PrimeOrderGroupFamily.vecSubMod
  congr 1; apply List.ext_getElem (by simp [h₀, h₁])
  intro i hi₁ _
  have hi : i < ℓ := by simpa [h₀, h₁] using hi₁
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, F.add_encode,
    smul_smul, ← add_smul, ZMod.natCast_zmod_val, ipfeDeltaFin]
  congr 2
  rw [PrimeOrderGroupFamily.subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod]
  ring

private theorem dotProductNat_eq_sum_fin {q ℓ : ℕ} (y v : List ℕ)
    (hy : y.length = ℓ) (hv : v.length = ℓ) :
    (PrimeOrderGroupFamily.dotProductNat q y v : ZMod q) =
      ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (v[i.val]'(hv ▸ i.isLt) : ZMod q) := by
  rw [PrimeOrderGroupFamily.dotProductNat_cast]
  have hzip : (y.zip v).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin ℓ =>
        (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (v[i.val]'(hv ▸ i.isLt) : ZMod q) := by
    apply List.ext_getElem (by simp [hy, hv])
    intro i _ _; simp [List.getElem_zip]
  rw [hzip, List.sum_ofFn]

private theorem ipfeKeyGen_shift_of_admissible (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) {y : List ℕ} (hy : y.length = ℓ)
    (hadm : PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₀ =
      PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₁) :
    ipfeKeyGen F d
        ⟨ℓ, List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val⟩ y =
      ipfeKeyGen F d ⟨ℓ, List.ofFn fun i => (β i).val⟩ y := by
  let q := F.order d
  let Δ := ipfeDeltaFin (q := q) pair h₀ h₁
  unfold ipfeKeyGen; congr 1
  have hlt₁ := PrimeOrderGroupFamily.dotProductNat_lt (F.prime_order d).pos y
    (List.ofFn fun i => (a * Δ i + β i).val)
  have hlt₂ := PrimeOrderGroupFamily.dotProductNat_lt (F.prime_order d).pos y
    (List.ofFn fun i => (β i).val)
  suffices hcast :
      (PrimeOrderGroupFamily.dotProductNat q y (List.ofFn fun i => (a * Δ i + β i).val) : ZMod q) =
        (PrimeOrderGroupFamily.dotProductNat q y (List.ofFn fun i => (β i).val) : ZMod q) by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hΔ0 : ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * Δ i = 0 := by
    have hadm' : (PrimeOrderGroupFamily.dotProductNat q y pair.msg₀ : ZMod q) =
        (PrimeOrderGroupFamily.dotProductNat q y pair.msg₁ : ZMod q) := congrArg Nat.cast hadm
    rw [dotProductNat_eq_sum_fin y pair.msg₀ hy h₀,
      dotProductNat_eq_sum_fin y pair.msg₁ hy h₁] at hadm'
    simp only [Δ, ipfeDeltaFin, mul_sub, Finset.sum_sub_distrib, hadm', sub_self]
  rw [dotProductNat_eq_sum_fin _ _ hy (by simp), dotProductNat_eq_sum_fin _ _ hy (by simp)]
  simp only [List.getElem_ofFn, ZMod.natCast_zmod_val]
  calc ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (a * Δ i + β i)
      = a * (∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * Δ i) +
          ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * β i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * β i := by rw [hΔ0, mul_zero, zero_add]

private theorem ipfeSimCiphertext_real_eq_encryptWith (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ℓ : ℕ} {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a b : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) (bit : Bool) :
    ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d ((a * b) • F.generator d))
        (ipfeDelta (F.order d) pair) (List.ofFn fun i => (β i).val) (pair.select bit) =
      ipfeEncryptWith F
        (ipfeMpkOf F d ℓ
          (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val))
        (pair.select bit) b.val := by
  have hsel : (pair.select bit).length = ℓ := by cases bit <;> simp [h₀, h₁]
  unfold ipfeSimCiphertext ipfeEncryptWith ipfeMpkOf ipfeDelta PrimeOrderGroupFamily.vecSubMod
  congr 1
  · simp [F.smul_encode]
  · apply List.ext_getElem (by simp [h₀, h₁, hsel])
    intro i hi₁ _
    have hi : i < ℓ := by simpa [h₀, h₁, hsel] using hi₁
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, F.add_encode,
      smul_smul, ← add_smul, ZMod.natCast_zmod_val, ipfeDeltaFin]
    congr 2
    rw [PrimeOrderGroupFamily.subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod]
    ring

private theorem ipfeSimCiphertext_random_shift (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (b c : ZMod (F.order d)) (beta : List ℕ) (hβ : beta.length = ℓ) :
    ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d ((c + 1) • F.generator d))
        (ipfeDelta (F.order d) pair) beta pair.msg₀ =
      ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d))
        (ipfeDelta (F.order d) pair) beta pair.msg₁ := by
  unfold ipfeSimCiphertext ipfeDelta PrimeOrderGroupFamily.vecSubMod
  congr 1; apply List.ext_getElem (by simp [h₀, h₁, hβ])
  intro i hi₁ _
  have hi : i < ℓ := by simpa [h₀, h₁, hβ] using hi₁
  simp only [List.getElem_map, List.getElem_zip, F.smul_encode, F.add_encode, smul_smul, ← add_smul]
  congr 2
  rw [PrimeOrderGroupFamily.subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod]
  ring

/-- **Exact vanishing in DDH-Random**: in the random DDH game (`w = c • g`), the uniform relabeling
`c ↦ c + 1` maps `Δ_i • ((c + 1) • g) + (x₀)_i • g = Δ_i • (c • g) + (x₁)_i • g`, so
`ipfeToDDHDistinguisher` has the **exact same output distribution** for `bit = false` and
`bit = true`. -/
theorem ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ) (A : SelectiveFEAdversaryOf (List ℕ)) (n : ℕ) :
    F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n =
      F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment,
    ipfeToDDHDistinguisher, ipfeSimBody, ProbComp.eval_bind, apply_ite ProbComp.eval,
    ProbComp.eval_pure]
  refine congrArg _ (funext fun d => congrArg _ (funext fun a => congrArg _ (funext fun b => ?_)))
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun ⟨pair, st₀⟩ => ?_)
  by_cases hv : ipfeValidPair (ℓ n) pair = true
  · have hlen := Bool.and_eq_true_iff.mp hv
    have h₀ : pair.msg₀.length = ℓ n := of_decide_eq_true hlen.1
    have h₁ : pair.msg₁.length = ℓ n := of_decide_eq_true hlen.2
    simp only [hv, ↓reduceIte, MessagePair.select_false, MessagePair.select_true]
    conv_lhs => rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun beta hbeta => ?_
    have hβlen : beta.length = ℓ n := length_of_mem_support_replicate hbeta
    conv_lhs => rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg _ (funext fun st₁ => ?_)
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.addRight (1 : ZMod (F.order d)))
      (fun c => ProbComp.eval ((A.guess n st₁ (encIPFECiphertext
        (ipfeSimCiphertext F d (F.encode d (b • F.generator d))
          (F.encode d (c • F.generator d)) (ipfeDelta (F.order d) pair) beta pair.msg₀))).run _))
      ).symm.trans (congrArg _ (funext fun c =>
        congrArg (fun ct => ProbComp.eval ((A.guess n st₁ (encIPFECiphertext ct)).run _))
          (ipfeSimCiphertext_random_shift F d h₀ h₁ b c beta hβlen)))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private noncomputable def ipfeRealBody (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ)
    (pair : MessagePair (List ℕ)) (st₀ : A.State₀) (sList : List ℕ) (r : ℕ) : Game :=
  let mpk := ipfeMpkOf F d ℓ sList
  let skNull := encIPFESk (ipfeKeyGen F d ⟨ℓ, sList⟩ (List.replicate ℓ 0))
  let oracle := ipfeSelectiveKeyOracle F d ℓ sList pair
  (ProbComp.eval ((A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle)).bind fun st₁ =>
    ProbComp.eval ((A.guess n st₁ (encIPFECiphertext
      (ipfeEncryptWith F mpk (pair.select bit) r))).run oracle)

private noncomputable def ipfeSelectiveIdealOn (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (A.commit n)).bind fun ⟨pair, st₀⟩ =>
    if ipfeValidPair ℓ pair then
      (PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val
    else
      PMF.pure false

private theorem ipfeEncryptWith_natCast_val (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (sList x : List ℕ) (r : ℕ) :
    ipfeEncryptWith F (ipfeMpkOf F d ℓ sList) x r =
      ipfeEncryptWith F (ipfeMpkOf F d ℓ sList) x (r : ZMod (F.order d)).val := by
  unfold ipfeEncryptWith ipfeMpkOf
  congr 1
  · simp [F.smul_encode]
  · rw [zip_map_left, List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => by
      simp only [Function.comp_apply, F.smul_encode, ZMod.natCast_zmod_val]

private theorem advantage_ipfeSelective_ideal_le (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval do
        let (pair, st₀) ← A.commit n
        if ipfeValidPair ℓ pair then
          let (mpk, msk) ← ipfeSetup F d ℓ n
          let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate ℓ 0))
          let oracle := ipfeSelectiveKeyOracle F d ℓ msk.skExps pair
          let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
          let ct ← ipfeEncrypt F n mpk (pair.select bit)
          (A.guess n st₁ (encIPFECiphertext ct)).run oracle
        else return false)
      (ipfeSelectiveIdealOn F d ℓ A bit n) ≤ 2 / 2 ^ n := by
  simp only [ipfeSelectiveIdealOn, ipfeSetup, ipfeEncrypt, bind_assoc, pure_bind,
    ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Game.advantage_bind_le_nnreal _ _ _ fun ⟨pair, st₀⟩ => ?_
  by_cases hv : ipfeValidPair ℓ pair = true
  · simp only [hv, ↓reduceIte]
    let kReal (sList : List ℕ) : Game :=
      (ProbComp.eval (F.sampleExp n d)).bind fun r => ipfeRealBody F d ℓ A bit n pair st₀ sList r
    have hcomm : ∀ sList : List ℕ,
        ((ProbComp.eval ((A.preQuery n st₀ (encIPFEMpk F (ipfeMpkOf F d ℓ sList))
          (encIPFESk (ipfeKeyGen F d ⟨ℓ, sList⟩ (List.replicate ℓ 0)))).run
            (ipfeSelectiveKeyOracle F d ℓ sList pair))).bind fun st₁ =>
          (ProbComp.eval (F.sampleExp n (ipfeMpkOf F d ℓ sList).desc)).bind fun r =>
            ProbComp.eval ((A.guess n st₁ (encIPFECiphertext
              (ipfeEncryptWith F (ipfeMpkOf F d ℓ sList) (pair.select bit) r))).run
              (ipfeSelectiveKeyOracle F d ℓ sList pair))) = kReal sList := fun _ => by
      rw [PMF.bind_comm]; rfl
    simp_rw [hcomm]
    have h1 : Game.advantage
        ((ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp (n + ℓ) d))).bind kReal)
        ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
          kReal (List.ofFn fun i => (s i).val)) ≤ 1 / 2 ^ n := by
      simpa only [PMF.bind_map, Function.comp_def] using
        Game.advantage_bind_le_of_closeTo (F.closeTo_replicate_sampleExp n ℓ d) kReal
    have h2 : Game.advantage
        ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
          kReal (List.ofFn fun i => (s i).val))
        ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val) ≤
        1 / 2 ^ n := by
      refine Game.advantage_bind_le_nnreal _ _ _ fun s => ?_
      dsimp only [kReal]
      have hr := F.advantage_bind_sampleExp_le n d fun r : ZMod (F.order d) =>
        ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val
      have heq : (ProbComp.eval (F.sampleExp n d)).bind
          (fun r => ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r) =
          (ProbComp.eval (F.sampleExp n d)).bind
          (fun r => ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val)
            (r : ZMod (F.order d)).val) :=
        congrArg _ (funext fun r => by dsimp only [ipfeRealBody]; rw [ipfeEncryptWith_natCast_val])
      simpa only [heq] using hr
    calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
          (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)
      _ = 2 / 2 ^ n := by rw [← add_div, one_add_one_eq_two]
  · simp [hv]

private theorem dotProductNat_replicate_zero (q ℓ : ℕ) (v : List ℕ) :
    PrimeOrderGroupFamily.dotProductNat q (List.replicate ℓ 0) v = 0 := by
  unfold PrimeOrderGroupFamily.dotProductNat
  induction ℓ generalizing v with
  | zero => simp
  | succ k ih => cases v with | nil => simp | cons _ xs => simp [List.replicate_succ, ih]

private theorem ipfeSimBody_real_eq_realBody (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ)
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (st₀ : A.State₀) (a b : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) :
    ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d) (b • F.generator d)
        ((a * b) • F.generator d) pair st₀ (List.ofFn fun i => (β i).val)) =
      ipfeRealBody F d ℓ A bit n pair st₀
        (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) b.val := by
  have hmpk := ipfeSimMpk_eq_ipfeMpkOf F d h₀ h₁ a β
  have hct := ipfeSimCiphertext_real_eq_encryptWith F d h₀ h₁ a b β bit
  have hnull := ipfeKeyGen_shift_of_admissible F d h₀ h₁ a β List.length_replicate
    (by rw [dotProductNat_replicate_zero, dotProductNat_replicate_zero])
  have horacle :
      ipfeSimKeyOracle F ⟨n, d, ℓ, pair, List.ofFn fun i => (β i).val⟩ =
        ipfeSelectiveKeyOracle F d ℓ
          (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) pair := by
    funext req
    unfold ipfeSimKeyOracle ipfeSelectiveKeyOracle
    cases hdec : decodeIPFEVec ℓ req.2 with
    | none => rfl
    | some y =>
      have hy : y.length = ℓ := (decodeIPFEVec_eq_some_iff.mp hdec).2
      simp only [Option.elim_some]
      split_ifs with hadm
      · simp only [decide_eq_true_eq] at hadm
        rw [ipfeKeyGen_shift_of_admissible F d h₀ h₁ a β hy hadm]
      · rfl
  simp only [ipfeSimBody, ipfeRealBody, ProbComp.eval_bind, hmpk, hct, ← hnull, horacle]

private theorem advantage_ddhReal_ipfeIdeal_le (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (ipfeToDDHDistinguisher F (fun _ => ℓ) A bit n d)))
      (ipfeSelectiveIdealOn F d ℓ A bit n) ≤ 1 / 2 ^ n := by
  simp only [eval_ddhRealExperiment, ipfeToDDHDistinguisher, ipfeSelectiveIdealOn,
    ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
  conv_lhs =>
    arg 1
    conv => enter [2, a]; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
  refine Game.advantage_bind_le_nnreal _ _ _ fun ⟨pair, st₀⟩ => ?_
  by_cases hv : ipfeValidPair ℓ pair = true
  · have hlen := Bool.and_eq_true_iff.mp hv
    have h₀ : pair.msg₀.length = ℓ := of_decide_eq_true hlen.1
    have h₁ : pair.msg₁.length = ℓ := of_decide_eq_true hlen.2
    simp only [hv, ↓reduceIte]
    have hIdealEq :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun β =>
              ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d) (b • F.generator d)
                ((a * b) • F.generator d) pair st₀ (List.ofFn fun i => (β i).val))) =
        ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val) := by
      have hinner : ∀ a b : ZMod (F.order d),
          ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun β =>
            ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d) (b • F.generator d)
              ((a * b) • F.generator d) pair st₀ (List.ofFn fun i => (β i).val))) =
          ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
            ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) b.val) := by
        intro a b
        simp_rw [ipfeSimBody_real_eq_realBody F d A bit n h₀ h₁ st₀ a b]
        exact PMF.uniformOfFintype_bind_equiv
          (Equiv.addLeft fun i => a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i)
          (fun s => ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) b.val)
      simp_rw [hinner]; rw [PMF.bind_const, PMF.bind_comm]
    rw [← hIdealEq]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a =>
      Game.advantage_bind_le_nnreal _ _ _ fun b => ?_
    simpa only [PMF.bind_map, Function.comp_def] using
      Game.advantage_bind_le_of_closeTo (F.closeTo_replicate_sampleExp n ℓ d)
        (fun beta => ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d)
          (b • F.generator d) ((a * b) • F.generator d) pair st₀ beta))
  · simp [hv, PMF.bind_const]

/-- **Concrete ABDP15 DDH-to-IPFE advantage bound**: for any group setup law `setup`, any
dimension schedule `ℓ`, any selective adversary `A`, and every security parameter `n`, the
selective IND-CPA advantage of `A` against strict-PPT DDH-IPFE is bounded by the sum of the DDH
advantages of `ipfeToDDHDistinguisher ... false` and `ipfeToDDHDistinguisher ... true` plus the
explicit `sampleExp` sampling slack `6 / 2 ^ n` (strictly `< 1` for all `n ≥ 3`). -/
theorem advantage_ipfeSelectiveGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (n : ℕ) :
    Game.advantage (ipfeSelectiveGame F setup ℓ A false n)
        (ipfeSelectiveGame F setup ℓ A true n) ≤
      Game.advantage
          (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A false) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) +
        Game.advantage
          (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n) +
        6 / 2 ^ n := by
  have hreal : ∀ bit : Bool,
      Game.advantage (ipfeSelectiveGame F setup ℓ A bit n)
        (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A bit) n) ≤ 3 / 2 ^ n := fun bit => by
    simp only [ipfeSelectiveGame, PrimeOrderGroupFamily.ddhRealGame, Game.withSetup,
      PMF.monad_bind_eq_bind]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have h1 := advantage_ipfeSelective_ideal_le F d (ℓ n) A bit n
    have h2 := advantage_ddhReal_ipfeIdeal_le F d (ℓ n) A bit n
    change Game.advantage _ (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
      (ipfeToDDHDistinguisher F (fun _ => ℓ n) A bit n d))) ≤ _
    calc _ ≤ Game.advantage _ (ipfeSelectiveIdealOn F d (ℓ n) A bit n) +
            Game.advantage (ipfeSelectiveIdealOn F d (ℓ n) A bit n) _ := Game.advantage_triangle ..
      _ ≤ 2 / 2 ^ n + 1 / 2 ^ n := by
          rw [Game.advantage_comm (ipfeSelectiveIdealOn F d (ℓ n) A bit n)]
          exact add_le_add h1 h2
      _ = 3 / 2 ^ n := by rw [← add_div]; norm_num
  have hrand := ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true F setup ℓ A n
  let aF := Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A false) n)
    (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n)
  let aT := Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
    (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
  have h1 : Game.advantage (ipfeSelectiveGame F setup ℓ A false n)
      (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) ≤ 3 / 2 ^ n + aF :=
    (Game.advantage_triangle _ (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A false) n)
      _).trans (add_le_add (hreal false) le_rfl)
  have h2 : Game.advantage (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
      (ipfeSelectiveGame F setup ℓ A true n) ≤ aT + 3 / 2 ^ n := by
    have h2a := hreal true; rw [Game.advantage_comm] at h2a
    calc _ ≤ Game.advantage (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
            (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n) +
          Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
            (ipfeSelectiveGame F setup ℓ A true n) := Game.advantage_triangle ..
      _ = aT + Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
            (ipfeSelectiveGame F setup ℓ A true n) := by rw [Game.advantage_comm]
      _ ≤ aT + 3 / 2 ^ n := add_le_add le_rfl h2a
  have h6 : (3 : ℝ≥0) / 2 ^ n + 3 / 2 ^ n = 6 / 2 ^ n := by rw [← add_div]; norm_num
  calc Game.advantage _ _
      ≤ Game.advantage _ (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) +
          Game.advantage (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) _ :=
        Game.advantage_triangle ..
    _ = Game.advantage _ (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) +
          Game.advantage (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n) _ := by
        rw [hrand]
    _ ≤ (3 / 2 ^ n + aF) + (aT + 3 / 2 ^ n) := add_le_add h1 h2
    _ = aF + aT + (3 / 2 ^ n + 3 / 2 ^ n) := by ring
    _ = aF + aT + 6 / 2 ^ n := by rw [h6]

/-- **DDH implies selective IND-CPA security of strict-PPT Inner-Product Functional Encryption**
(library formulation of the ABDP15 1-slot DDH-IPFE reduction over `PrimeOrderGroupFamily`): under
`F.DDH setup` and any unary polynomial-time dimension schedule `ℓ`, every uniform strict (oracle)
PPT selective adversary has negligible advantage in `ipfeSelectiveGame F setup ℓ`. -/
theorem DDH.ipfe_selectiveINDCPA {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IPFESelectiveINDCPA F setup ℓ := by
  intro A hA
  have h₀ := hDDH _ (isPPT_ipfeToDDHDistinguisher F hℓ hA false)
  have h₁ := hDDH _ (isPPT_ipfeToDDHDistinguisher F hℓ hA true)
  negligible using fun n => advantage_ipfeSelectiveGame_le F setup ℓ A n

/-! ### Negative attack witnesses and non-vacuity checks -/

/-- Constant-zero null functionality over Boolean messages: `F.eval [] m = some false` (so `false`
and `true` are admissible) and `some m` on any non-empty identifier. -/
@[expose] def boolConstNullFunctionality : WordFunctionality Bool Bool := fun _ =>
  { eval := fun f m => if f = [] then some false else some m, null := [] }

/-- Word-level cleartext FE scheme for Boolean messages: encryption outputs `[m]`. -/
@[expose] def cleartextBoolWordFE : WordFE Bool Bool := fun _ =>
  { setup := pure ([], []), keyGen := fun _ f => pure f, encrypt := fun _ m => pure [m],
    decrypt := fun f c => match c with | [m] => if f = [] then some false else some m | _ => none }

/-- Adaptive attack adversary breaking `cleartextBoolWordFE` without making any key queries. -/
@[expose] def cleartextBoolAdversary : FEAdversaryOf Bool where
  State := Unit; encState := encUnit
  choose _ _ _ := pure (⟨false, true⟩, ()); guess _ _ ct := pure (ct == [true])

/-- `cleartextBoolAdversary` is uniform strict oracle PPT. -/
theorem isPPT_cleartextBoolAdversary : cleartextBoolAdversary.IsPPT encBool where
  choose := by realize_ppt [cleartextBoolAdversary]
  guess := by realize_ppt [cleartextBoolAdversary]

/-- **Negative attack witness for adaptive FE IND-CPA**: `cleartextBoolAdversary` breaks
`cleartextBoolWordFE` with exact advantage `1`. -/
theorem cleartext_feAdaptive_advantage_eq_one (n : ℕ) :
    Experiment.advantage
      (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolAdversary false n)
      (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolAdversary true n) = 1 := by
  simp [Experiment.advantage, feAdaptiveExperiment, cleartextBoolWordFE,
    boolConstNullFunctionality, cleartextBoolAdversary, FE.Functionality.admissible,
    Game.succProbability]

/-- `cleartextBoolWordFE` is NOT adaptively IND-CPA secure for `boolConstNullFunctionality`. -/
theorem not_feAdaptiveINDCPA_cleartext :
    ¬ FEAdaptiveINDCPA (fun _ _ _ _ => true) encBool cleartextBoolWordFE
        boolConstNullFunctionality := fun h =>
  not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h cleartextBoolAdversary isPPT_cleartextBoolAdversary).congr
      cleartext_feAdaptive_advantage_eq_one)

/-- Selective attack adversary breaking `cleartextBoolWordFE` with exact advantage `1`. -/
@[expose] def cleartextBoolSelectiveAdversary : SelectiveFEAdversaryOf Bool where
  State₀ := Unit; encState₀ := encUnit; State₁ := Unit; encState₁ := encUnit
  commit _ := pure (⟨false, true⟩, ()); preQuery _ _ _ _ := pure ()
  guess _ _ ct := pure (ct == [true])

/-- `cleartextBoolSelectiveAdversary` is uniform strict (oracle) PPT. -/
theorem isPPT_cleartextBoolSelectiveAdversary : cleartextBoolSelectiveAdversary.IsPPT encBool where
  commit := by realize_ppt [cleartextBoolSelectiveAdversary]
  preQuery := by realize_ppt [cleartextBoolSelectiveAdversary]
  guess := by realize_ppt [cleartextBoolSelectiveAdversary]

/-- **Negative attack witness for `FESelectiveSimSecure`**: `cleartextBoolWordFE` is not
simulation-secure for `boolConstNullFunctionality`. -/
theorem not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality := by
  intro hsim
  have hind := hsim.feSelectiveINDCPA (valid := fun _ _ _ _ => true)
    (by realize_ppt) (by realize_ppt [boolConstNullFunctionality])
    (by
      have hconst : ComputableInPolyTime
          (fun x : FEAgreementInput Bool =>
            decide (x.fnWord = [] ∨ x.pair.msg₀ = x.pair.msg₁))
          (encFEAgreementInput Bool encBool) encBool := by realize_ppt
      refine ComputableInPolyTime.of_enc_eq hconst fun x => ?_
      simp only [boolConstNullFunctionality]
      split_ifs with h <;> simp [h])
  have hneg := hind cleartextBoolSelectiveAdversary isPPT_cleartextBoolSelectiveAdversary
  have hone : ∀ n, Game.advantage
      (ProbComp.eval (feSelectiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolSelectiveAdversary false n))
      (ProbComp.eval (feSelectiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolSelectiveAdversary true n)) = 1 := fun n => by
    simp [feSelectiveExperiment, cleartextBoolWordFE, boolConstNullFunctionality,
      cleartextBoolSelectiveAdversary, Game.succProbability]
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) (hneg.congr hone)

/-- Broken IPFE variant whose master public key leaks the entire master secret key `msk`. -/
@[expose] noncomputable def leakyIPFESelectiveGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let (mpk, msk) ← ipfeSetup F d (ℓ n) n
      let leakedMpk := encProd (encIPFEMpk F) encIPFEMsk (mpk, msk)
      let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate (ℓ n) 0))
      let oracle := ipfeSelectiveKeyOracle F d (ℓ n) msk.skExps pair
      let st₁ ← (A.preQuery n st₀ leakedMpk skNull).run oracle
      let ct ← ipfeEncrypt F n mpk (pair.select bit)
      (A.guess n st₁ (encIPFECiphertext ct)).run oracle
    else
      return false

/-- Selective adversary attacking `leakyIPFESelectiveGame` on `x₀ = [1, 2]`, `x₁ = [2, 0]`
(`ℓ = 2`): queries the non-zero admissible key `y = [2, 1]` and uses the leaked `msk` to decrypt
coordinate `[1, 0]`. -/
@[expose] noncomputable def leakyIPFEAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) :
    SelectiveFEAdversaryOf (List ℕ) where
  State₀ := Unit
  encState₀ := encUnit
  State₁ := List Bool
  encState₁ := encBits
  commit _ := pure (⟨[1, 2], [2, 0]⟩, ())
  preQuery _ _ leakedMpk _ := do
    let _ ← ProbOracleComp.query ((), encList encNat [2, 1])
    return leakedMpk
  guess _ leakedMpk ctWord :=
    let mskExps :=
      ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode
        (dropDelimited (dropDelimited leakedMpk))).getD []
    let c0 := undelimit ctWord
    let cWords :=
      ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits)).decode
        (dropDelimited ctWord)).getD []
    let decWord := ipfeDecryptWord F d (ipfeKeyGen F d ⟨2, mskExps⟩ [1, 0]) ⟨c0, cWords⟩
    pure (decide (decWord = F.encode d ((2 : ZMod (F.order d)) • F.generator d)))

/-- **Negative attack witness for broken (key-leaking) IPFE**: on any prime-order group `d`,
`leakyIPFEAdversary F d` breaks `leakyIPFESelectiveGame` at `ℓ = 2` with advantage `1`. -/
theorem leakyIPFE_selective_advantage_eq_one (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    Game.advantage
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) false n)
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) true n) = 1 := by
  have h12 : F.generator d ≠ ((2 : ZMod (F.order d)) • F.generator d) := by
    intro h
    have h12' : (1 : ZMod (F.order d)) = 2 := F.smul_generator_injective d (by simpa using h)
    exact one_ne_zero (by linear_combination -h12' : (1 : ZMod (F.order d)) = 0)
  have heval : ∀ bit : Bool,
      leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) bit n = PMF.pure bit := by
    intro bit
    simp only [leakyIPFESelectiveGame, leakyIPFEAdversary, ipfeValidPair, ipfeSetup, ipfeEncrypt,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      List.length_cons, List.length_nil, decide_true, Bool.and_self, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, bind_assoc,
      pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun s hs => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun r _ => ?_).trans (PMF.bind_const _ _)
    have hslen : s.length = 2 := length_of_mem_support_replicate hs
    have hct := ipfeDecryptWord_ipfeEncryptWith F d hslen
      (by cases bit <;> rfl : ((⟨[1, 2], [2, 0]⟩ : MessagePair _).select bit).length = 2)
      (y := [1, 0]) rfl r
    have hdot : (PrimeOrderGroupFamily.dotProductNat (F.order d) [1, 0]
        ((⟨[1, 2], [2, 0]⟩ : MessagePair _).select bit) : ZMod (F.order d)) =
        if bit then 2 else 1 := by
      cases bit <;> simp [PrimeOrderGroupFamily.dotProductNat_cast]
    simp only [encIPFEMsk_apply, encIPFECiphertext_apply, undelimit_encProd_encBits,
      dropDelimited_encProd, PartialDecoder.decode_enc, Option.getD_some]
    change PMF.pure (decide (ipfeDecryptWord F d (ipfeKeyGen F d ⟨2, s⟩ [1, 0])
      (ipfeEncryptWith F (ipfeMpkOf F d 2 s) ((⟨[1, 2], [2, 0]⟩ : MessagePair _).select bit) r) =
      F.encode d ((2 : ZMod (F.order d)) • F.generator d))) = PMF.pure bit
    simp only [hct, hdot, (F.encode_injective d).eq_iff]
    cases bit
    · simp [h12]
    · simp
  rw [heval false, heval true]; simp [Game.succProbability]

/-- Non-degenerate concrete IPFE parameter check (`q = 7`, `ℓ = 2`): `x₀ = [1, 2] ≠ [2, 0] = x₁`,
`y = [2, 1]` is admissible (`⟨y, x₀⟩ = 4 = ⟨y, x₁⟩ mod 7`), and `y' = [1, 0]` distinguishes them. -/
theorem ipfe_nondegenerate_q7_witness :
    Nat.Prime 7 ∧
      ([1, 2] : List ℕ) ≠ [2, 0] ∧
      PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [1, 2] =
        PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [2, 0] ∧
      PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [1, 2] ≠
        PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [2, 0] := by
  decide

/-- Concrete `< 1` regime check for the `sampleExp` sampling slack `6 / 2 ^ n` in
`advantage_ipfeSelectiveGame_le`: strictly below `1` whenever `3 ≤ n`. -/
theorem ipfeConcreteSlack_lt_one {n : ℕ} (hn : 3 ≤ n) : (6 : ℝ≥0) / (2 : ℝ≥0) ^ n < 1 := by
  rw [div_lt_one (by positivity)]
  have h8 : (8 : ℕ) ≤ 2 ^ n :=
    (by norm_num : (8 : ℕ) = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by norm_num) hn)
  exact_mod_cast (by omega : 6 < 2 ^ n)

/-- Trivial constant-ciphertext FE scheme (non-vacuity witness achieving advantage `0 < 1`). -/
@[expose] def constWordFE {Msg Out : Type} : WordFE Msg Out := fun _ =>
  { setup := pure ([], []), keyGen := fun _ _ => pure [], encrypt := fun _ _ => pure [],
    decrypt := fun _ _ => none }

/-- **Non-vacuity witness for selective FE IND-CPA**: `constWordFE` achieves exact advantage
`0 < 1` against every adversary `A`. -/
theorem constFE_selective_advantage_eq_zero {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (F : WordFunctionality Msg Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    Experiment.advantage (feSelectiveExperiment valid constWordFE F A false n)
      (feSelectiveExperiment valid constWordFE F A true n) = 0 := by
  simp [Experiment.advantage, feSelectiveExperiment, constWordFE]

end Cslib.Crypto.AdvancedEnc
