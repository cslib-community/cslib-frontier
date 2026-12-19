/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# End-to-End Verifiable Voting and Idealized-ZK Helios Homomorphic ElGamal Elections

This module formalizes End-to-End (E2E) verifiable election abstractions and game-based security
properties — ballot privacy (`BPRIV`-style left-or-right indistinguishability, [BernhardEtAl2015]),
universal verifiability / tally integrity ([CramerGennaroSchoenmakers1997]; [Adida2008]), and
receipt-freeness boundaries ([Benaloh2006]; [Adida2008]) — together with a unified Helios-style
additively homomorphic ElGamal election scheme built directly on
`Cslib.Crypto.Protocols.ElGamalMixnet`.

## Model and scope

* **Unified idealized-ZK algebraic Helios model**: `heliosScheme n g` carries no plaintext vote or
  randomness on the bulletin board (`Proof := Unit`, `TallyProof := Unit`) and does not hardwire
  `sk` into `verifyTally`. Instead, `verifyBallot` checks the idealized zero-knowledge `{0, 1}`
  ciphertext membership relation `∃ v r, b.payload = enc g pk (voteScalar v • g) r`, and
  `verifyTally` checks the idealized zero-knowledge Chaum–Pedersen decryption relation
  `∃ sk', pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board)`. Fiat–Shamir NIZK
  soundness/extraction in the random-oracle model and small-range discrete-log tally extraction are
  out of scope.
* **Computational swapped-ballot privacy**: for unmixed bulletin boards,
  `swappedBallotPair_indistinguishable_of_indcpa` and
  `heliosTwoVoterSwap_indistinguishable_of_ddh` prove uniform strict-PPT two-voter swapped-ballot
  privacy under `Encryption.INDCPA` and `PrimeOrderGroupFamily.DDH`, via certified `IsPPT` hybrid
  reductions (`swappedBallotHop₀`, `swappedBallotHop₁`), paired with a broken plaintext-encryption
  attack witness (`swappedBallotPairGame_plaintext_advantage_one`).
* **Checked boundary witnesses on every game**:
  - `UniversalVerifiabilityGame`: `unvalidatedHelios_ballotStuffing_succProbability_one` achieves
    `Game.succProbability = 1` when `{0, 1}` validation is omitted;
    `validatedHelios_universalVerifiability_nonvacuous` and `validElGamalTally_zmod5_both_sides`
    certify `Game.succProbability = 0 < 1` and show both `ValidElGamalTally` and
    `¬ ValidElGamalTally` are satisfiable over `ZMod 5`.
  - `BallotPrivacyGame`: `unmixedDetHelios_equalTally_ballotPrivacy_advantage_one` breaks privacy
    with `Game.advantage = 1` on equal-tally distinct profiles `![false, true]` vs `![true, false]`
    by inspecting `board.entries 0`; `mixedHelios_equalTally_ballotPrivacy_nonvacuous` achieves
    `Game.advantage = 0 < 1` on the exact same profiles under honest mixed `heliosScheme`; and
    `mixedHelios_ballotPrivacy_advantage_one_of_ne_tally` certifies unequal-tally separation.
  - `ReceiptFreenessGame`: `receiptRevealingHelios_breaks_receiptFreeness` proves
    `Game.advantage = 1` for randomness-revealing Helios against every simulator;
    `pedersen_receiptFreeness_advantage_zero` and `receiptFreenessGame_nonvacuous_zmod5` certify
    a trapdoor-hiding Pedersen ballot scheme achieving `Game.advantage = 0 < 1` directly on
    `ReceiptFreenessGame` where `verifyReceipt` accepts both honest and forged receipts; and
    `reEncryptedHelios_coercer_check_prob` shows re-encryption lowers randomness-receipt
    acceptance probability from `1` to `(q : ℝ)⁻¹`.

## Main definitions

* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.Ballot`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.Receipt`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.BulletinBoard`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.TallyResult`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.VotingScheme`: core E2E verifiable voting
  domain structures.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.BallotPrivacyGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.UniversalVerifiabilityGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.ReceiptFreenessGame`: canonical `Game`-based
  security experiments.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.voteScalar`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.tallyBool`: binary vote embedding and exact yes
  count.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.heliosScheme`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.unvalidatedHeliosScheme`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.mixedBoardDist`: unified idealized-ZK Helios
  scheme, unvalidated ballot-stuffing variant, and mix-rerandomized board-casting channel.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.pedersenBallotScheme`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.pedersenFakeReceipt`: trapdoor-hiding Pedersen
  ballot commitment scheme and receipt-forging simulator witnessing `ReceiptFreenessGame`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotPairGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotHop₀`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotHop₁`: direct two-voter
  swapped-ballot privacy experiment and certified PPT hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.exists_perm_of_tallyBool_eq`: two binary vote
  profiles have equal tally iff they agree up to a voter permutation.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.helios_tally_correct`: homomorphic ElGamal
  tallying decrypts the sum of encrypted binary votes to `(tallyBool v : ZMod q) • g`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.helios_universalVerifiability_sound`,
  `helios_universalVerifiability_succProbability_zero`: under injective `c ↦ c • g`, every
  verified board and tally in `heliosScheme` satisfies `ValidElGamalTally`, giving
  `Game.succProbability = 0`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.mixedHelios_ballotPrivacy_advantage_zero`,
  `mixedHelios_ballotPrivacy_indistinguishableWithin`: exact `0`-advantage ballot privacy for
  equal-tally binary profiles under mix-rerandomized casting on `heliosScheme`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotPair_indistinguishable_of_indcpa`,
  `heliosTwoVoterSwap_indistinguishable_of_ddh`: computational two-voter swapped-ballot privacy
  under `Encryption.INDCPA` and `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.receiptRevealingHelios_breaks_receiptFreeness`,
  `pedersen_receiptFreeness_advantage_zero`, `reEncryptedHelios_coercer_check_prob`: sharp
  receipt-freeness separation (`Game.advantage = 1` vs `0`) and re-encryption unbinding (`1 / q`).

## References

* [R. Cramer, R. Gennaro, B. Schoenmakers, *A Secure and Optimally Efficient Multi-Authority
  Election Scheme*, EUROCRYPT 1997][CramerGennaroSchoenmakers1997].
* [J. Benaloh, *Simple Verifiable Elections*, EVT 2006][Benaloh2006].
* [B. Adida, *Helios: Web-based Open-Audit Voting*, USENIX Security 2008][Adida2008].
* [D. Bernhard, V. Cortier, D. Galindo, O. Pereira, B. Warinschi, *SoK: A Comprehensive Analysis
  of Game-Based Ballot Privacy Definitions*, IEEE S&P 2015][BernhardEtAl2015].
-/

public section

namespace Cslib.Crypto.Protocols.Voting.VerifiableVoting

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.ElGamalMixnet
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Core E2E verifiable voting domain structures -/

/-- A cast ballot pairing an encrypted vote `payload` with a ballot-validity `validityProof`. -/
@[ext]
structure Ballot (Payload Proof : Type*) where
  /-- Encrypted vote payload published on the bulletin board. -/
  payload : Payload
  /-- Validity witness or proof certifying that `payload` encodes an admissible vote. -/
  validityProof : Proof

/-- Decidable equality on `Ballot` when payload and proof equality are decidable. -/
instance Ballot.instDecidableEq {Payload Proof : Type*} [DecidableEq Payload] [DecidableEq Proof] :
    DecidableEq (Ballot Payload Proof)
  | ⟨p₁, w₁⟩, ⟨p₂, w₂⟩ =>
    if hp : p₁ = p₂ then
      if hw : w₁ = w₂ then isTrue (by subst hp hw; rfl)
      else isFalse fun h => hw (by cases h; rfl)
    else isFalse fun h => hp (by cases h; rfl)

/-- Voter-held audit receipt carrying a verification `token`. -/
@[ext]
structure Receipt (Token : Type*) where
  /-- Receipt artifact returned to the voter upon casting (e.g., encryption randomness or
  commitment opening). -/
  token : Token

/-- Decidable equality on `Receipt` when token equality is decidable. -/
instance Receipt.instDecidableEq {Token : Type*} [DecidableEq Token] :
    DecidableEq (Receipt Token)
  | ⟨t₁⟩, ⟨t₂⟩ =>
    if ht : t₁ = t₂ then isTrue (by subst ht; rfl)
    else isFalse fun h => ht (by cases h; rfl)

/-- Public append-only election bulletin board indexing each voter's published ballot. -/
@[ext]
structure BulletinBoard (Voter Payload Proof : Type*) where
  /-- Published ballot recorded for each voter index. -/
  entries : Voter → Ballot Payload Proof

/-- Published election tally paired with its universal-verifiability proof artifact. -/
@[ext]
structure TallyResult (Tally TallyProof : Type*) where
  /-- Announced election outcome. -/
  tally : Tally
  /-- Publicly checkable proof certifying consistency of `tally` with the bulletin board. -/
  tallyProof : TallyProof

/-- Decidable equality on `TallyResult` when tally and tally-proof equality are decidable. -/
instance TallyResult.instDecidableEq {Tally TallyProof : Type*} [DecidableEq Tally]
    [DecidableEq TallyProof] : DecidableEq (TallyResult Tally TallyProof)
  | ⟨t₁, p₁⟩, ⟨t₂, p₂⟩ =>
    if ht : t₁ = t₂ then
      if hp : p₁ = p₂ then isTrue (by subst ht hp; rfl)
      else isFalse fun h => hp (by cases h; rfl)
    else isFalse fun h => ht (by cases h; rfl)

/-- An abstract end-to-end verifiable voting scheme with probabilistic ballot casting, public
ballot and tally verification, tally computation, and receipt verification. -/
structure VotingScheme (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Probabilistically cast a vote under election public key `pk`, outputting a published
  ballot and a voter receipt. -/
  cast : PK → Vote → PMF (Ballot Payload Proof × Receipt Token)
  /-- Publicly verify that a published ballot encodes an admissible vote under `pk`. -/
  verifyBallot : PK → Ballot Payload Proof → Bool
  /-- Compute the election tally and tally verification proof from the bulletin board using
  `sk`. -/
  tally : PK → SK → BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof
  /-- Publicly verify that an announced `TallyResult` is consistent with the bulletin board. -/
  verifyTally : PK → BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof → Bool
  /-- Check whether a voter receipt opens `ballot` to `vote` under `pk`. -/
  verifyReceipt : PK → Vote → Ballot Payload Proof → Receipt Token → Bool

/-! ### Canonical `Game`-based security experiments -/

/-- `BPRIV`-style left-or-right ballot privacy experiment ([BernhardEtAl2015]): compares two vote
profiles `(profile₀, profile₁)` cast through a board-generation channel `castBoard`, handing both
the published bulletin board and the resulting tally to `distinguisher`. -/
structure BallotPrivacyGame (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme Voter Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Election secret key used to compute the announced tally. -/
  sk : SK
  /-- Left challenge vote profile (`bit = false`). -/
  profile₀ : Voter → Vote
  /-- Right challenge vote profile (`bit = true`). -/
  profile₁ : Voter → Vote
  /-- Board-casting channel mapping a vote profile to a distribution over bulletin boards. -/
  castBoard : PK → (Voter → Vote) → PMF (BulletinBoard Voter Payload Proof)
  /-- Distinguisher observing the published bulletin board and announced tally result. -/
  distinguisher : BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof → Game

namespace BallotPrivacyGame

/-- The left (`bit = false`) or right (`bit = true`) ballot-privacy experiment as a `Game`. -/
@[expose] noncomputable def world
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (bit : Bool) : Game :=
  (G.castBoard G.pk (if bit then G.profile₁ else G.profile₀)).bind fun board =>
    G.distinguisher board (G.scheme.tally G.pk G.sk board)

/-- Left world (`bit = false`) simplifies to casting `profile₀`. -/
@[simp, scoped grind =]
theorem world_false {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world false = (G.castBoard G.pk G.profile₀).bind fun board =>
      G.distinguisher board (G.scheme.tally G.pk G.sk board) := rfl

/-- Right world (`bit = true`) simplifies to casting `profile₁`. -/
@[simp, scoped grind =]
theorem world_true {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world true = (G.castBoard G.pk G.profile₁).bind fun board =>
      G.distinguisher board (G.scheme.tally G.pk G.sk board) := rfl

/-- Distinguishing advantage `Game.advantage (G.world false) (G.world true) : ℝ≥0`. -/
@[expose] noncomputable def advantage
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame Voter Vote PK SK Payload Proof Token Tally TallyProof) : ℝ≥0 :=
  Game.advantage (G.world false) (G.world true)

/-- Advantage unfolds directly to `Game.advantage (G.world false) (G.world true)`. -/
@[simp, scoped grind =]
theorem advantage_eq {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.advantage = Game.advantage (G.world false) (G.world true) := rfl

end BallotPrivacyGame

/-- Universal verifiability / tally-integrity soundness game: an adversary outputs a candidate
`(board, result)` pair and wins iff every ballot verifies, `verifyTally` accepts, and the
ground-truth validity predicate `validTally board result` fails. -/
structure UniversalVerifiabilityGame
    (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) [Fintype Voter] where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme Voter Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Ground-truth valid-tally predicate certifying that all ballots decode to valid votes and
  `result.tally` equals their exact tally. -/
  validTally : BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof → Prop
  /-- Decidability of `validTally` so the game outputs a Boolean event. -/
  decValid : DecidablePred
    (fun p : BulletinBoard Voter Payload Proof × TallyResult Tally TallyProof =>
      validTally p.1 p.2)
  /-- Forgery adversary producing a candidate bulletin board and tally result. -/
  adversary : PMF (BulletinBoard Voter Payload Proof × TallyResult Tally TallyProof)

namespace UniversalVerifiabilityGame

/-- Boolean check whether every voter entry on `board` passes `scheme.verifyBallot pk`. -/
@[expose] def allBallotsValid {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (board : BulletinBoard Voter Payload Proof) : Bool :=
  @decide (∀ i : Voter, G.scheme.verifyBallot G.pk (board.entries i) = true)
    (Fintype.decidableForallFintype)

/-- The universal-verifiability soundness experiment as a `Game`: succeeds iff all ballots verify,
the tally verifies, and the ground-truth validity predicate fails. -/
@[expose] noncomputable def run
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*} [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof) : Game :=
  G.adversary.map fun ⟨board, res⟩ =>
    G.allBallotsValid board && G.scheme.verifyTally G.pk board res &&
      !(@decide (G.validTally board res) (G.decValid (board, res)))

/-- Characterization of when `allBallotsValid` evaluates to `true`. -/
@[simp, scoped grind =]
theorem allBallotsValid_eq_true_iff
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*} [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (board : BulletinBoard Voter Payload Proof) :
    G.allBallotsValid board = true ↔
      ∀ i : Voter, G.scheme.verifyBallot G.pk (board.entries i) = true := by
  simp only [allBallotsValid, decide_eq_true_eq]

end UniversalVerifiabilityGame

/-- Receipt-freeness / coercion-resistance game: compares an honest coerced voter casting `vFake`
(`bit = false`) against an evasive voter casting `vReal` and running `fakeReceipt` to forge a
coercer-facing receipt (`bit = true`). -/
structure ReceiptFreenessGame (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme Voter Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Voter's genuinely intended vote (`bit = true`). -/
  vReal : Vote
  /-- Coercer's demanded vote (`bit = false`). -/
  vFake : Vote
  /-- Fake-receipt simulator invoked by an evasive voter who cast `vReal`. -/
  fakeReceipt : PK → Vote → Vote → Ballot Payload Proof → Receipt Token → PMF (Receipt Token)
  /-- Coercer distinguisher inspecting the voter's published ballot and presented receipt. -/
  coercer : Ballot Payload Proof → Receipt Token → Game

namespace ReceiptFreenessGame

/-- The honest-coerced (`bit = false`) or evasive-voter (`bit = true`) receipt-freeness
experiment as a `Game`. -/
@[expose] noncomputable def world
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (bit : Bool) : Game :=
  if bit then
    (G.scheme.cast G.pk G.vReal).bind fun ⟨ballot, rcptReal⟩ =>
      (G.fakeReceipt G.pk G.vReal G.vFake ballot rcptReal).bind fun rcptFake =>
        G.coercer ballot rcptFake
  else
    (G.scheme.cast G.pk G.vFake).bind fun ⟨ballot, rcpt⟩ =>
      G.coercer ballot rcpt

/-- World `false` runs honest casting of `vFake`. -/
@[simp, scoped grind =]
theorem world_false {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world false = (G.scheme.cast G.pk G.vFake).bind fun ⟨ballot, rcpt⟩ =>
      G.coercer ballot rcpt := rfl

/-- World `true` runs casting of `vReal` followed by `fakeReceipt`. -/
@[simp, scoped grind =]
theorem world_true {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world true = (G.scheme.cast G.pk G.vReal).bind fun ⟨ballot, rcptReal⟩ =>
      (G.fakeReceipt G.pk G.vReal G.vFake ballot rcptReal).bind fun rcptFake =>
        G.coercer ballot rcptFake := rfl

/-- Coercer distinguishing advantage `Game.advantage (G.world false) (G.world true) : ℝ≥0`. -/
@[expose] noncomputable def advantage
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) : ℝ≥0 :=
  Game.advantage (G.world false) (G.world true)

/-- Advantage unfolds directly to `Game.advantage (G.world false) (G.world true)`. -/
@[simp, scoped grind =]
theorem advantage_eq {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.advantage = Game.advantage (G.world false) (G.world true) := rfl

end ReceiptFreenessGame

/-! ### Binary vote embedding and permutation equivalence of equal tallies -/

/-- Embed a binary vote `Bool` into `ZMod q`: `false ↦ 0` and `true ↦ 1`. -/
@[expose] def voteScalar {q : ℕ} (v : Bool) : ZMod q :=
  if v then 1 else 0

/-- `voteScalar false = 0`. -/
@[simp, scoped grind =]
theorem voteScalar_false {q : ℕ} : voteScalar (q := q) false = 0 := rfl

/-- `voteScalar true = 1`. -/
@[simp, scoped grind =]
theorem voteScalar_true {q : ℕ} : voteScalar (q := q) true = 1 := rfl

/-- Exact integer count of `true` votes in a binary voter profile `v : Fin n → Bool`. -/
@[expose] def tallyBool {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => v i = true).card

/-- The tally of `n` binary votes is at most `n`. -/
theorem tallyBool_le {n : ℕ} (v : Fin n → Bool) : tallyBool v ≤ n := by
  simpa only [tallyBool, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => v i = true)

scoped grind_pattern tallyBool_le => tallyBool v

/-- Summing `voteScalar (v i)` over all voters equals the cast of `tallyBool v` in `ZMod q`. -/
theorem sum_voteScalar_eq_tallyBool {q n : ℕ} (v : Fin n → Bool) :
    (∑ i : Fin n, voteScalar (q := q) (v i)) = (tallyBool v : ZMod q) := by
  simp only [voteScalar, tallyBool, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_zero, add_zero]

/-- Split `Fin n` into the voters casting `true` and the voters casting `false`. -/
private def splitBoolEquiv {n : ℕ} (v : Fin n → Bool) :
    Fin n ≃ {i : Fin n // v i = true} ⊕ {i : Fin n // v i = false} where
  toFun i :=
    if h : v i = true then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by
    dsimp only
    split_ifs <;> rfl
  right_inv x := by
    cases x with
    | inl a => simp only [Sum.elim_inl, a.property, ↓reduceDIte]
    | inr a => simp only [Sum.elim_inr, a.property, Bool.false_eq_true, ↓reduceDIte]

/-- **Equal binary tallies iff voter-permuted profiles**: two binary vote profiles
`v₀, v₁ : Fin n → Bool` have identical `tallyBool` if and only if they differ by a permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_tallyBool_eq {n : ℕ} (v₀ v₁ : Fin n → Bool) :
    tallyBool v₀ = tallyBool v₁ ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, v₀ i = v₁ (σ i) := by
  constructor
  · intro hEq
    have hCardT :
        Fintype.card {i : Fin n // v₀ i = true} = Fintype.card {i : Fin n // v₁ i = true} := by
      simpa only [Fintype.card_subtype, tallyBool] using hEq
    have hCompl (v : Fin n → Bool) :
        Fintype.card {i : Fin n // v i = true} + Fintype.card {i : Fin n // v i = false} = n := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using
        (Fintype.card_congr (splitBoolEquiv v)).symm
    have hCardF :
        Fintype.card {i : Fin n // v₀ i = false} = Fintype.card {i : Fin n // v₁ i = false} := by
      have h0 := hCompl v₀
      have h1 := hCompl v₁
      omega
    let eT : {i : Fin n // v₀ i = true} ≃ {i : Fin n // v₁ i = true} :=
      Fintype.equivOfCardEq hCardT
    let eF : {i : Fin n // v₀ i = false} ≃ {i : Fin n // v₁ i = false} :=
      Fintype.equivOfCardEq hCardF
    let σ : Equiv.Perm (Fin n) :=
      (splitBoolEquiv v₀).trans ((Equiv.sumCongr eT eF).trans (splitBoolEquiv v₁).symm)
    refine ⟨σ, fun i => ?_⟩
    cases h : v₀ i
    · have hσ : σ i = (eF ⟨i, h⟩).val := by
        simp only [σ, Equiv.trans_apply, splitBoolEquiv, Equiv.coe_fn_mk, h, Bool.false_eq_true,
          ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_symm_mk, Sum.elim_inr]
      rw [hσ, (eF ⟨i, h⟩).property]
    · have hσ : σ i = (eT ⟨i, h⟩).val := by
        simp only [σ, Equiv.trans_apply, splitBoolEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_symm_mk, Sum.elim_inl]
      rw [hσ, (eT ⟨i, h⟩).property]
  · rintro ⟨σ, hσ⟩
    refine Finset.card_equiv σ fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ]

/-! ### Unified idealized-ZK Helios homomorphic ElGamal voting -/

section HeliosAlgebra

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Homomorphic sum of all encrypted ballot payloads on a `Fin n` bulletin board. -/
@[expose] def boardCiphertextSum {n : ℕ} {Proof : Type*}
    (board : BulletinBoard (Fin n) (Ciphertext G) Proof) : Ciphertext G :=
  ∑ i : Fin n, (board.entries i).payload

/-- Construct a bulletin board of encrypted Helios ballots (with `Proof := Unit`, revealing no
plaintext votes or randomness on the board) from votes `v` and randomness `r`. -/
@[expose] def mkHeliosBoard {n : ℕ} (g pk : G) (v : Fin n → Bool) (r : Fin n → ZMod q) :
    BulletinBoard (Fin n) (Ciphertext G) Unit :=
  ⟨fun i => ⟨enc g pk (voteScalar (q := q) (v i) • g) (r i), ()⟩⟩

omit [NeZero q] [DecidableEq G] in
/-- Field projection for `mkHeliosBoard`. -/
@[simp, scoped grind =]
theorem mkHeliosBoard_entries {n : ℕ} (g pk : G) (v : Fin n → Bool) (r : Fin n → ZMod q)
    (i : Fin n) :
    (mkHeliosBoard g pk v r).entries i =
      ⟨enc g pk (voteScalar (q := q) (v i) • g) (r i), ()⟩ := rfl

/-- **Unified idealized-ZK Helios homomorphic ElGamal voting scheme**
([CramerGennaroSchoenmakers1997]; [Adida2008]):
* `cast` encrypts `voteScalar v • g` with uniform randomness `r`, publishes only the ciphertext
  (`Proof := Unit`) without leaking `(v, r)` onto the bulletin board, and returns `⟨r⟩` as the
  voter-held receipt.
* `verifyBallot` checks the idealized zero-knowledge `{0, 1}` ciphertext membership relation
  `∃ v r, b.payload = enc g pk (voteScalar v • g) r`.
* `tally` homomorphically sums all board ciphertexts and decrypts with `sk`.
* `verifyTally` checks the idealized zero-knowledge Chaum–Pedersen decryption relation
  `∃ sk', pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board)` without hardwiring `sk`.
* `verifyReceipt` checks whether a voter-supplied randomness token opens the ballot ciphertext to
  `v`. -/
@[expose] noncomputable def heliosScheme (n : ℕ) (g : G) :
    VotingScheme (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit where
  cast pk v :=
    (PMF.uniformOfFintype (ZMod q)).map fun r =>
      (⟨enc g pk (voteScalar (q := q) v • g) r, ()⟩, ⟨r⟩)
  verifyBallot pk b :=
    open scoped Classical in
    decide (∃ (v : Bool) (r : ZMod q), b.payload = enc g pk (voteScalar (q := q) v • g) r)
  tally _ sk board := ⟨dec sk (boardCiphertextSum board), ()⟩
  verifyTally pk board res :=
    open scoped Classical in
    decide (∃ sk' : ZMod q, pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board))
  verifyReceipt pk v b rcpt :=
    decide (b.payload = enc g pk (voteScalar (q := q) v • g) rcpt.token)

/-- **Broken unvalidated Helios variant** differing from `heliosScheme n g` solely by omitting the
`{0, 1}` ballot-validity check (`verifyBallot := fun _ _ => true`) while retaining exact
idealized-ZK tally verification. -/
@[expose] noncomputable def unvalidatedHeliosScheme (n : ℕ) (g : G) :
    VotingScheme (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
  { heliosScheme (q := q) n g with verifyBallot := fun _ _ => true }

/-- **Homomorphic tally correctness** ([CramerGennaroSchoenmakers1997]; [Adida2008]): decrypting
the homomorphic sum of encrypted binary votes `v : Fin n → Bool` under `pk = sk • g` yields
`(tallyBool v : ZMod q) • g`, independently of all ballot encryption randomness `r`. -/
theorem helios_tally_correct {n : ℕ} (g : G) (sk : ZMod q) (v : Fin n → Bool)
    (r : Fin n → ZMod q) :
    ((heliosScheme (q := q) n g).tally (sk • g) sk (mkHeliosBoard g (sk • g) v r)).tally =
      (tallyBool v : ZMod q) • g := by
  change dec sk (∑ i : Fin n, enc g (sk • g) (voteScalar (q := q) (v i) • g) (r i)) = _
  rw [dec_sum_enc_smul, sum_voteScalar_eq_tallyBool]

/-- An honestly encrypted Helios ballot passes `heliosScheme.verifyBallot`. -/
@[simp, scoped grind =]
theorem helios_verifyBallot_enc {n : ℕ} (g pk : G) (v : Bool) (r : ZMod q) :
    (heliosScheme (q := q) n g).verifyBallot pk ⟨enc g pk (voteScalar (q := q) v • g) r, ()⟩ =
      true := by
  classical
  simp only [heliosScheme, decide_eq_true_eq]
  exact ⟨v, r, rfl⟩

/-- Honestly computed Helios tallies pass `heliosScheme.verifyTally`. -/
@[simp, scoped grind =]
theorem helios_verifyTally_tally {n : ℕ} (g : G) (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Unit) :
    (heliosScheme (q := q) n g).verifyTally (sk • g) board
      ((heliosScheme (q := q) n g).tally (sk • g) sk board) = true := by
  classical
  simp only [heliosScheme, decide_eq_true_eq]
  exact ⟨sk, rfl, rfl⟩

/-- **Honest Helios verification completeness**: every ballot on `mkHeliosBoard g (sk • g) v r`
passes `verifyBallot`, and the honestly computed tally passes `verifyTally`. -/
theorem helios_honest_verifies {n : ℕ} (g : G) (sk : ZMod q) (v : Fin n → Bool)
    (r : Fin n → ZMod q) :
    (∀ i : Fin n, (heliosScheme (q := q) n g).verifyBallot (sk • g)
      ((mkHeliosBoard g (sk • g) v r).entries i) = true) ∧
      (heliosScheme (q := q) n g).verifyTally (sk • g) (mkHeliosBoard g (sk • g) v r)
        ((heliosScheme (q := q) n g).tally (sk • g) sk (mkHeliosBoard g (sk • g) v r)) = true :=
  ⟨fun i => by simp only [mkHeliosBoard_entries, helios_verifyBallot_enc],
    helios_verifyTally_tally g sk _⟩

/-- Ground-truth valid-tally predicate for an ElGamal bulletin board: there exists a binary vote
profile `v : Fin n → Bool` such that every ballot decrypts to `voteScalar (v i) • g` and the
announced tally equals `(tallyBool v : ZMod q) • g`. -/
@[expose] def ValidElGamalTally {n : ℕ} {Proof TallyProof : Type*} (g : G) (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Proof)
    (res : TallyResult G TallyProof) : Prop :=
  ∃ v : Fin n → Bool,
    (∀ i : Fin n, dec sk (board.entries i).payload = voteScalar (q := q) (v i) • g) ∧
    res.tally = (tallyBool v : ZMod q) • g

/-- **Idealized-ZK universal verifiability soundness** ([CramerGennaroSchoenmakers1997];
[Adida2008]): whenever `c ↦ c • g` is injective, every bulletin board whose ballots pass
`(heliosScheme n g).verifyBallot (sk • g)` and whose tally passes `verifyTally (sk • g)` satisfies
`ValidElGamalTally g sk board res`. -/
theorem helios_universalVerifiability_sound {n : ℕ} {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Unit)
    (res : TallyResult G Unit)
    (hBallots : ∀ i : Fin n, (heliosScheme (q := q) n g).verifyBallot (sk • g) (board.entries i) =
      true)
    (hTally : (heliosScheme (q := q) n g).verifyTally (sk • g) board res = true) :
    ValidElGamalTally (q := q) g sk board res := by
  classical
  have hBallotEx : ∀ i : Fin n, ∃ (v : Bool) (r : ZMod q),
      (board.entries i).payload = enc g (sk • g) (voteScalar (q := q) v • g) r := fun i =>
    of_decide_eq_true (hBallots i)
  choose v r hvr using hBallotEx
  obtain ⟨sk', hpk, hres⟩ := of_decide_eq_true hTally
  have hsk : sk = sk' := hinj hpk
  subst hsk
  have hDec : ∀ i : Fin n, dec sk (board.entries i).payload = voteScalar (q := q) (v i) • g := by
    intro i
    rw [hvr i, dec_enc]
  refine ⟨v, hDec, ?_⟩
  rw [hres, boardCiphertextSum, dec_sum]
  simp only [hDec, ← Finset.sum_smul, sum_voteScalar_eq_tallyBool]

/-- **Idealized-ZK universal verifiability game soundness (`Game.succProbability = 0`)**: under
injective `c ↦ c • g`, no adversary can produce a verified bulletin board and verified tally in
`heliosScheme` violating `ValidElGamalTally`. -/
theorem helios_universalVerifiability_succProbability_zero {n : ℕ} {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (sk : ZMod q)
    (adv : PMF (BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit))
    (decV : DecidablePred fun p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨heliosScheme (q := q) n g, sk • g, ValidElGamalTally (q := q) g sk, decV, adv⟩
    Game.succProbability game.run = 0 := by
  intro game
  rw [Game.succProbability_eq_zero_iff]
  have hfalse : ∀ p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit,
      (game.allBallotsValid p.1 && game.scheme.verifyTally game.pk p.1 p.2 &&
        !(@decide (game.validTally p.1 p.2) (game.decValid p))) = false := by
    intro ⟨board, res⟩
    by_cases hb : game.allBallotsValid board = true
    · by_cases ht : game.scheme.verifyTally game.pk board res = true
      · have hval : game.validTally board res :=
          helios_universalVerifiability_sound hinj sk board res
            ((UniversalVerifiabilityGame.allBallotsValid_eq_true_iff game board).mp hb) ht
        have hdec : @decide (game.validTally board res) (game.decValid (board, res)) = true :=
          @decide_eq_true _ (game.decValid (board, res)) hval
        simp only [hb, ht, Bool.true_and, hdec, Bool.not_true]
      · simp only [Bool.not_eq_true] at ht
        simp only [hb, ht, Bool.and_false, Bool.false_and]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_and]
  rw [UniversalVerifiabilityGame.run,
    show (fun p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit =>
        game.allBallotsValid p.1 && game.scheme.verifyTally game.pk p.1 p.2 &&
          !(@decide (game.validTally p.1 p.2) (game.decValid p))) = Function.const _ false from
      funext hfalse,
    PMF.map_const]

/-- Real-valued probability corollary `Pr[game.run] = 0` for validated Helios universal
verifiability. -/
theorem helios_universalVerifiability_prob_zero {n : ℕ} {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (sk : ZMod q)
    (adv : PMF (BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit))
    (decV : DecidablePred fun p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨heliosScheme (q := q) n g, sk • g, ValidElGamalTally (q := q) g sk, decV, adv⟩
    Pr[game.run] = 0 := by
  intro game
  have h := helios_universalVerifiability_succProbability_zero hinj sk adv decV
  rw [← Game.coe_succProbability, h, NNReal.coe_zero]

/-! ### Ballot-stuffing attack and non-vacuity witnesses -/

/-- Single-voter ballot-stuffing board encrypting the invalid vote `2 • g` instead of a `{0, 1}`
vote, paired with its exact decrypted tally `2 • g`. -/
@[expose] def ballotStuffingBoard (g pk : G) :
    BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit :=
  (⟨fun _ => ⟨enc g pk (((2 : ℕ) : ZMod q) • g) (0 : ZMod q), ()⟩⟩,
    ⟨((2 : ℕ) : ZMod q) • g, ()⟩)

omit [NeZero q] [DecidableEq G] in
/-- Helper showing that `ballotStuffingBoard` violates `ValidElGamalTally` whenever `q ≥ 3` is
prime, `Fintype.card G = q`, and `g ≠ 0`. -/
private theorem not_validElGamalTally_ballotStuffingBoard [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (hq3 : 3 ≤ q) {g : G} (hg : g ≠ 0) (sk : ZMod q) :
    ¬ ValidElGamalTally (q := q) g sk (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2 := by
  have hbij := ZMod.smul_left_bijective_of_card_eq hcard hg
  rintro ⟨v, hdec, -⟩
  have h0 := hdec 0
  simp only [ballotStuffingBoard, dec_enc] at h0
  have hscalar : ((2 : ℕ) : ZMod q) = voteScalar (q := q) (v 0) := hbij.injective h0
  have hval := congrArg ZMod.val hscalar
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < q)] at hval
  cases hv : v 0
  · simp only [hv, voteScalar_false, ZMod.val_zero] at hval
    omega
  · simp only [hv, voteScalar_true, ZMod.val_one] at hval
    omega

/-- **Ballot-stuffing attack witness (`Game.succProbability = 1`)**: in a prime-order group `G`
of order `q ≥ 3` with `g ≠ 0`, omitting the `{0, 1}` validity check (`unvalidatedHeliosScheme`)
lets a single malicious voter cast `2 • g`, passing `verifyBallot` and `verifyTally` while
violating `ValidElGamalTally` with exact success probability `1`. -/
theorem unvalidatedHelios_ballotStuffing_succProbability_one [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (hq3 : 3 ≤ q) {g : G} (hg : g ≠ 0) (sk : ZMod q)
    (decV : DecidablePred fun p : BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin 1) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨unvalidatedHeliosScheme (q := q) 1 g, sk • g, ValidElGamalTally (q := q) g sk, decV,
        PMF.pure (ballotStuffingBoard (q := q) g (sk • g))⟩
    Game.succProbability game.run = 1 := by
  classical
  intro game
  have hnotValid := not_validElGamalTally_ballotStuffingBoard hcard hq3 hg sk
  have hTally : game.scheme.verifyTally game.pk
      (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2 = true := by
    simp only [game, unvalidatedHeliosScheme, heliosScheme, ballotStuffingBoard, boardCiphertextSum,
      Fin.sum_univ_one, decide_eq_true_eq]
    exact ⟨sk, rfl, (dec_enc g (((2 : ℕ) : ZMod q) • g) sk (0 : ZMod q)).symm⟩
  have hAll : game.allBallotsValid (ballotStuffingBoard (q := q) g (sk • g)).1 = true := by
    rw [UniversalVerifiabilityGame.allBallotsValid_eq_true_iff]
    intro _
    rfl
  have hDec : @decide (game.validTally (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2)
      (game.decValid (ballotStuffingBoard (q := q) g (sk • g))) = false :=
    @decide_eq_false _ (game.decValid (ballotStuffingBoard (q := q) g (sk • g))) hnotValid
  rw [Game.succProbability_eq_one_iff, UniversalVerifiabilityGame.run, PMF.pure_map]
  simp only [hAll, hTally, Bool.true_and, hDec, Bool.not_false]

/-- **Ballot-stuffing advantage witness (`Game.advantage = 1`)**: the ballot-stuffing attack
distinguishes the unvalidated Helios soundness game from `PMF.pure false` with exact advantage
`1`. -/
theorem unvalidatedHelios_ballotStuffing_advantage_one [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (hq3 : 3 ≤ q) {g : G} (hg : g ≠ 0) (sk : ZMod q)
    (decV : DecidablePred fun p : BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin 1) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨unvalidatedHeliosScheme (q := q) 1 g, sk • g, ValidElGamalTally (q := q) g sk, decV,
        PMF.pure (ballotStuffingBoard (q := q) g (sk • g))⟩
    Game.advantage game.run (PMF.pure false) = 1 := by
  intro game
  rw [Game.advantage_pure_false]
  exact unvalidatedHelios_ballotStuffing_succProbability_one hcard hq3 hg sk decV

/-- **Non-vacuity witness for validated Helios universal verifiability**: against the same
ballot-stuffing adversary (confirming `¬ ValidElGamalTally` is satisfiable in `G` of prime order
`q ≥ 3`), the validated `heliosScheme` achieves `Game.succProbability = 0 < 1`. -/
theorem validatedHelios_universalVerifiability_nonvacuous [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (hq3 : 3 ≤ q) {g : G} (hg : g ≠ 0) (sk : ZMod q)
    (decV : DecidablePred fun p : BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let stuffed := ballotStuffingBoard (q := q) g (sk • g)
    let game : UniversalVerifiabilityGame (Fin 1) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨heliosScheme (q := q) 1 g, sk • g, ValidElGamalTally (q := q) g sk, decV, PMF.pure stuffed⟩
    (¬ ValidElGamalTally (q := q) g sk stuffed.1 stuffed.2) ∧
      Game.succProbability game.run < 1 := by
  intro stuffed game
  have hinj := (ZMod.smul_left_bijective_of_card_eq hcard hg).injective
  refine ⟨not_validElGamalTally_ballotStuffingBoard hcard hq3 hg sk, ?_⟩
  rw [helios_universalVerifiability_succProbability_zero hinj sk (PMF.pure stuffed) decV]
  exact zero_lt_one

/-! ### Mix-rerandomized ballot privacy (`BPRIV`, `Game.advantage = 0`) on unified `heliosScheme` -/

variable (q) in
/-- Mix-rerandomized board-casting channel for `heliosScheme`: each voter encrypts their binary
vote under fresh uniform randomness `r : Fin n → ZMod q` and the resulting ballot vector passes
through `ElGamalMixnet.shuffleDist q g pk` before publication. -/
@[expose] noncomputable def mixedBoardDist {n : ℕ} (g pk : G) (v : Fin n → Bool) :
    PMF (BulletinBoard (Fin n) (Ciphertext G) Unit) :=
  ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r =>
    shuffleDist q g pk fun i => enc g pk (voteScalar (q := q) (v i) • g) (r i)).map
      fun cts => ⟨fun i => ⟨cts i, ()⟩⟩

omit [DecidableEq G] in
/-- **Mix-rerandomized board distribution invariance**: whenever `c ↦ c • g` is surjective and two
binary profiles `v₀, v₁` have equal tally,
`mixedBoardDist q g (sk • g) v₀ = mixedBoardDist q g (sk • g) v₁`. -/
theorem mixedBoardDist_eq_of_tallyBool_eq {n : ℕ} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁) :
    mixedBoardDist q g (sk • g) v₀ = mixedBoardDist q g (sk • g) v₁ := by
  obtain ⟨σ, hσ⟩ := (exists_perm_of_tallyBool_eq v₀ v₁).mp hTally
  simp only [mixedBoardDist]
  congr 1
  congr 1
  funext r
  exact shuffleDist_eq_of_perm hg sk σ fun i => by simp only [dec_enc, hσ]

/-- **Mix-rerandomized `BPRIV` ballot privacy (world equality)** on the unified `heliosScheme`:
under surjective `c ↦ c • g`, any two equal-tally binary vote profiles induce identical
`(BulletinBoard, TallyResult)` game distributions, even against an unbounded distinguisher knowing
the tally and `sk`. -/
theorem mixedHelios_ballotPrivacy_world_eq {n : ℕ} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁)
    (D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game) :
    let game : BallotPrivacyGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨heliosScheme (q := q) n g, sk • g, sk, v₀, v₁, mixedBoardDist q g, D⟩
    game.world false = game.world true := by
  intro game
  simp only [BallotPrivacyGame.world_false, BallotPrivacyGame.world_true, game]
  rw [mixedBoardDist_eq_of_tallyBool_eq hg sk hTally]

/-- **Exact `0`-advantage mix-rerandomized ballot privacy** ([BernhardEtAl2015]) on the unified
`heliosScheme`: equal-tally binary vote profiles have `advantage = 0` under `mixedBoardDist`. -/
theorem mixedHelios_ballotPrivacy_advantage_zero {n : ℕ} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁)
    (D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game) :
    let game : BallotPrivacyGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨heliosScheme (q := q) n g, sk • g, sk, v₀, v₁, mixedBoardDist q g, D⟩
    game.advantage = 0 := by
  intro game
  rw [BallotPrivacyGame.advantage_eq, mixedHelios_ballotPrivacy_world_eq hg sk hTally D,
    Game.advantage_self]

/-- **Concrete `0`-error `Game.IndistinguishableWithin` ballot privacy** for mix-rerandomized
`heliosScheme` over any security-parameter-indexed family of groups and equal-tally profiles. -/
theorem mixedHelios_ballotPrivacy_indistinguishableWithin (qF : ℕ → ℕ) (GF : ℕ → Type*)
    (nF : ℕ → ℕ) (gF : ∀ k, GF k) (skF : ∀ k, ZMod (qF k))
    (v₀F v₁F : ∀ k, Fin (nF k) → Bool)
    [∀ k, NeZero (qF k)] [∀ k, AddCommGroup (GF k)] [∀ k, Module (ZMod (qF k)) (GF k)]
    [∀ k, DecidableEq (GF k)]
    (hg : ∀ k, Function.Surjective fun c : ZMod (qF k) => c • gF k)
    (hTally : ∀ k, tallyBool (v₀F k) = tallyBool (v₁F k))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ k, BulletinBoard (Fin (nF k)) (Ciphertext (GF k)) Unit →
      TallyResult (GF k) Unit → Game) :
    Game.IndistinguishableWithin
      (fun A k => (BallotPrivacyGame.mk (heliosScheme (q := qF k) (nF k) (gF k))
        (skF k • gF k) (skF k) (v₀F k) (v₁F k) (mixedBoardDist (qF k) (gF k)) (D A k)).world
        false)
      (fun A k => (BallotPrivacyGame.mk (heliosScheme (q := qF k) (nF k) (gF k))
        (skF k • gF k) (skF k) (v₀F k) (v₁F k) (mixedBoardDist (qF k) (gF k)) (D A k)).world
        true)
      Within (fun _ _ => 0) := by
  intro k _ A _
  dsimp only
  rw [mixedHelios_ballotPrivacy_world_eq (hg k) (skF k) (hTally k) (D A k), Game.advantage_self]

/-- **Equal-tally necessity witness (`Game.advantage = 1`)**: when two binary vote profiles yield
distinct group-encoded tallies `(tallyBool v₀ : ZMod q) • g ≠ (tallyBool v₁ : ZMod q) • g`, a
distinguisher reading the announced tally breaks `BallotPrivacyGame` with exact advantage `1`. -/
theorem mixedHelios_ballotPrivacy_advantage_one_of_ne_tally {n : ℕ} (g : G) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool}
    (hne : (tallyBool v₀ : ZMod q) • g ≠ (tallyBool v₁ : ZMod q) • g) :
    let D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game :=
      fun _ res => PMF.pure (decide (res.tally = (tallyBool v₀ : ZMod q) • g))
    let game : BallotPrivacyGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨heliosScheme (q := q) n g, sk • g, sk, v₀, v₁, mixedBoardDist q g, D⟩
    game.advantage = 1 := by
  intro D game
  have hTallyShuffle (v : Fin n → Bool) (rCast : Fin n → ZMod q)
      (π : Equiv.Perm (Fin n)) (r : Fin n → ZMod q) :
      dec sk (∑ i : Fin n, shuffle g (sk • g) π r
          (fun j => enc g (sk • g) (voteScalar (q := q) (v j) • g) (rCast j)) i) =
        (tallyBool v : ZMod q) • g := by
    rw [dec_sum]
    simp only [shuffle, dec_reEnc, dec_enc]
    rw [Equiv.sum_comp π fun j => voteScalar (q := q) (v j) • g, ← Finset.sum_smul,
      sum_voteScalar_eq_tallyBool]
  have hWorld (v : Fin n → Bool) :
      (mixedBoardDist q g (sk • g) v).bind
          (fun board => D board ((heliosScheme (q := q) n g).tally (sk • g) sk board)) =
        PMF.pure (decide ((tallyBool v : ZMod q) • g = (tallyBool v₀ : ZMod q) • g)) := by
    simp only [mixedBoardDist, shuffleDist, heliosScheme, boardCiphertextSum, D, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rCast _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun π _ => ?_
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => by
      rw [hTallyShuffle v rCast π r]
  rw [BallotPrivacyGame.advantage_eq, BallotPrivacyGame.world_false, BallotPrivacyGame.world_true]
  change Game.advantage
    ((mixedBoardDist q g (sk • g) v₀).bind fun board =>
      D board ((heliosScheme (q := q) n g).tally (sk • g) sk board))
    ((mixedBoardDist q g (sk • g) v₁).bind fun board =>
      D board ((heliosScheme (q := q) n g).tally (sk • g) sk board)) = 1
  rw [hWorld v₀, hWorld v₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- Broken deterministic board-casting channel that publishes unmixed ballots with fixed zero
randomness `r = 0`. -/
@[expose] noncomputable def detBoardDist {n : ℕ} (g pk : G) (v : Fin n → Bool) :
    PMF (BulletinBoard (Fin n) (Ciphertext G) Unit) :=
  PMF.pure (mkHeliosBoard (q := q) g pk v fun _ => 0)

/-- Two-voter swapped-ballot `BallotPrivacyGame` corollary with trivial receipt `Unit`: for
equal-tally swapped profiles `![vFake, vReal]` and `![vReal, vFake]`, `mixedBoardDist` gives
`Game.advantage = 0` against any distinguisher observing the board, tally, and trivial receipt. -/
theorem mixedHelios_twoVoterSwap_trivialReceipt_advantage_zero {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q) (vReal vFake : Bool)
    (D : BulletinBoard (Fin 2) (Ciphertext G) Unit → TallyResult G Unit → Receipt Unit → Game) :
    let prof₀ : Fin 2 → Bool := ![vFake, vReal]
    let prof₁ : Fin 2 → Bool := ![vReal, vFake]
    let game : BallotPrivacyGame (Fin 2) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨heliosScheme (q := q) 2 g, sk • g, sk, prof₀, prof₁, mixedBoardDist q g,
        fun board res => D board res ⟨()⟩⟩
    game.advantage = 0 := by
  intro prof₀ prof₁ game
  have hTally : tallyBool prof₀ = tallyBool prof₁ := by
    refine (exists_perm_of_tallyBool_eq prof₀ prof₁).mpr ⟨Equiv.swap (0 : Fin 2) 1, fun i => ?_⟩
    fin_cases i <;> rfl
  exact mixedHelios_ballotPrivacy_advantage_zero hg sk hTally
    (fun board res => D board res ⟨()⟩)

/-! ### Receipt-freeness / coercion-resistance boundary theorems -/

omit [NeZero q] [DecidableEq G] in
/-- **Ciphertext binding of binary votes in a prime-order group**: if `Fintype.card G = q` (`q`
prime) and `g ≠ 0`, distinct binary votes or distinct randomness never produce the same ElGamal
ciphertext. -/
theorem enc_voteScalar_inj [Fact q.Prime] [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (pk : G) {v₁ v₂ : Bool} {r₁ r₂ : ZMod q}
    (h : enc g pk (voteScalar (q := q) v₁ • g) r₁ = enc g pk (voteScalar (q := q) v₂ • g) r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have hbij := ZMod.smul_left_bijective_of_card_eq hcard hg
  have hr : r₁ = r₂ := hbij.injective (congrArg Ciphertext.c₁ h)
  subst hr
  have hc₂ : r₁ • pk + voteScalar (q := q) v₁ • g = r₁ • pk + voteScalar (q := q) v₂ • g :=
    congrArg Ciphertext.c₂ h
  have hvScalar : voteScalar (q := q) v₁ = voteScalar (q := q) v₂ :=
    hbij.injective (add_left_cancel hc₂)
  refine ⟨?_, rfl⟩
  cases v₁ <;> cases v₂
  · rfl
  · exact absurd hvScalar.symm one_ne_zero
  · exact absurd hvScalar one_ne_zero
  · rfl

/-- **Impossibility of receipt-freeness for randomness-revealing Helios (`Game.advantage = 1`)**:
in a prime-order group `G` (`Fintype.card G = q`, `g ≠ 0`), when a voter's encryption randomness
is checkable via `heliosScheme.verifyReceipt`, **no** fake-receipt simulator `sim` can evade a
coercer demanding `vFake ≠ vReal`; the coercer checking `verifyReceipt pk vFake ballot rcpt`
achieves exact `advantage = 1`. -/
theorem receiptRevealingHelios_breaks_receiptFreeness [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (n : ℕ) (sk : ZMod q)
    {vReal vFake : Bool} (hne : vReal ≠ vFake)
    (sim : G → Bool → Bool → Ballot (Ciphertext G) Unit → Receipt (ZMod q) →
      PMF (Receipt (ZMod q))) :
    let scheme := heliosScheme (q := q) n g
    let pk := sk • g
    let coercer : Ballot (Ciphertext G) Unit → Receipt (ZMod q) → Game :=
      fun b rcpt => PMF.pure (scheme.verifyReceipt pk vFake b rcpt)
    let game : ReceiptFreenessGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨scheme, pk, vReal, vFake, sim, coercer⟩
    game.advantage = 1 := by
  intro scheme pk coercer game
  have hFalse : game.world false = PMF.pure true := by
    simp only [ReceiptFreenessGame.world_false, game, scheme, heliosScheme, coercer, PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    simp only [Function.comp_def, decide_true]
  have hTrue : game.world true = PMF.pure false := by
    simp only [ReceiptFreenessGame.world_true, game, scheme, heliosScheme, coercer, PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rcptFake _ => ?_
    have hneq : enc g pk (voteScalar (q := q) vReal • g) r ≠
        enc g pk (voteScalar (q := q) vFake • g) rcptFake.token :=
      fun heq => hne (enc_voteScalar_inj hcard hg pk heq).1
    simp only [decide_eq_false hneq]
  rw [ReceiptFreenessGame.advantage_eq, hFalse, hTrue]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

omit [DecidableEq G] in
/-- **Receipt-unbinding via re-encryption (`Game.advantage = 0`)**: when cast ballots pass through
`ElGamalMixnet.reEncDist q g (sk • g)` before publication, any two ciphertexts decrypting to the
same vote produce identically distributed published ballots, unconditionally erasing the voter's
initial encryption randomness (`advantage = 0`). -/
theorem reEncryptedHelios_receipt_unbinding {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    (v : Bool) (r₀ r₁ : ZMod q) (coercer : Ciphertext G → Game) :
    Game.advantage
      ((reEncDist q g (sk • g) (enc g (sk • g) (voteScalar (q := q) v • g) r₀)).bind coercer)
      ((reEncDist q g (sk • g) (enc g (sk • g) (voteScalar (q := q) v • g) r₁)).bind coercer) =
      0 := by
  have hdec : dec sk (enc g (sk • g) (voteScalar (q := q) v • g) r₀) =
      dec sk (enc g (sk • g) (voteScalar (q := q) v • g) r₁) := by
    simp only [dec_enc]
  rw [reEncDist_eq_of_dec_eq hg sk hdec, Game.advantage_self]

/-- **Re-encryption defeats deterministic randomness-receipt verification**: if a voter's ballot
`enc g pk (voteScalar v • g) r₀` is re-randomized by `ElGamalMixnet.reEncDist` before posting,
the probability that the posted ciphertext still matches a claimed randomness `rClaim` drops from
`1` to exactly `(q : ℝ)⁻¹` in a prime-order group `G` (`g ≠ 0`). -/
theorem reEncryptedHelios_coercer_check_prob [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (pk : G) (v : Bool) (r₀ rClaim : ZMod q) :
    Pr[(reEncDist q g pk (enc g pk (voteScalar (q := q) v • g) r₀)).map fun ct =>
        decide (ct = enc g pk (voteScalar (q := q) v • g) rClaim)] = (q : ℝ)⁻¹ := by
  have hEq :
      (reEncDist q g pk (enc g pk (voteScalar (q := q) v • g) r₀)).map
          (fun ct => decide (ct = enc g pk (voteScalar (q := q) v • g) rClaim)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r' => PMF.pure (decide (rClaim - r₀ = r')) := by
    rw [reEncDist, PMF.map_comp, PMF.map]
    congr 1
    funext r'
    simp only [Function.comp_def, reEnc_enc]
    congr 1
    refine decide_eq_decide.mpr ?_
    constructor
    · intro h
      have hadd := (enc_voteScalar_inj hcard hg pk h).2
      exact (eq_sub_of_add_eq' hadd).symm
    · intro hr
      rw [← hr, add_sub_cancel]
  rw [hEq, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **Trapdoor-hiding Pedersen ballot scheme** (witnessing `ReceiptFreenessGame` non-vacuity and
exact receipt-freeness): under public commitment base `pk = t • g`, casting vote `v` draws uniform
opening `r : ZMod q`, publishes `voteScalar v • pk + r • g`, and issues `⟨r⟩` as the receipt;
`verifyReceipt` checks exact Pedersen opening equality. -/
@[expose] noncomputable def pedersenBallotScheme (n : ℕ) (g : G) :
    VotingScheme (Fin n) Bool G (ZMod q) G Unit (ZMod q) G Unit where
  cast pk v :=
    (PMF.uniformOfFintype (ZMod q)).map fun r =>
      (⟨voteScalar (q := q) v • pk + r • g, ()⟩, ⟨r⟩)
  verifyBallot _ _ := true
  tally _ _ _ := ⟨0, ()⟩
  verifyTally _ _ _ := true
  verifyReceipt pk v b rcpt :=
    decide (b.payload = voteScalar (q := q) v • pk + rcpt.token • g)

/-- Trapdoor receipt-forging simulator for `pedersenBallotScheme`: knowing trapdoor `t` with
`pk = t • g`, shifts the real opening `rReal` to `rReal + (voteScalar vReal - voteScalar vFake) * t`
so the original ballot opens cleanly to `vFake`. -/
@[expose] noncomputable def pedersenFakeReceipt (t : ZMod q) :
    G → Bool → Bool → Ballot G Unit → Receipt (ZMod q) → PMF (Receipt (ZMod q)) :=
  fun _ vReal vFake _ rcptReal =>
    PMF.pure ⟨rcptReal.token + (voteScalar (q := q) vReal - voteScalar (q := q) vFake) * t⟩

omit [NeZero q] [DecidableEq G] in
/-- Algebraic Pedersen trapdoor identity: shifting opening `r` by `(a - b) * t` opens a commitment
under `pk = t • g` from `a` to `b`. -/
private theorem pedersen_trapdoor_eq (g : G) (t a b r : ZMod q) :
    b • (t • g) + (r + (a - b) * t) • g = a • (t • g) + r • g := by
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

/-- **Both honest and forged Pedersen receipts pass `verifyReceipt`**: for `pk = t • g`, an honest
opening of `vFake` passes `verifyReceipt`, and the trapdoor-shifted opening produced by
`pedersenFakeReceipt t` on a ballot cast for `vReal` also passes `verifyReceipt` for `vFake`. -/
theorem pedersen_verifyReceipt_real_and_fake (n : ℕ) (g : G) (t : ZMod q)
    (vReal vFake : Bool) (r : ZMod q) :
    let scheme := pedersenBallotScheme (q := q) n g
    let pk := t • g
    let bFake : Ballot G Unit := ⟨voteScalar (q := q) vFake • pk + r • g, ()⟩
    let bReal : Ballot G Unit := ⟨voteScalar (q := q) vReal • pk + r • g, ()⟩
    let rForged : Receipt (ZMod q) :=
      ⟨r + (voteScalar (q := q) vReal - voteScalar (q := q) vFake) * t⟩
    scheme.verifyReceipt pk vFake bFake ⟨r⟩ = true ∧
      scheme.verifyReceipt pk vFake bReal rForged = true := by
  intro scheme pk bFake bReal rForged
  refine ⟨?_, ?_⟩
  · simp only [scheme, pedersenBallotScheme, bFake, decide_true]
  · simp only [scheme, pedersenBallotScheme, bReal, rForged, pk, decide_eq_true_eq]
    exact (pedersen_trapdoor_eq g t (voteScalar (q := q) vReal) (voteScalar (q := q) vFake) r).symm

/-- **Exact `0`-advantage receipt-freeness directly on `ReceiptFreenessGame`**: for
`pedersenBallotScheme` under `pk = t • g` with `pedersenFakeReceipt t`, the honest coerced world
(`vFake`) and the evasive world (`vReal` + forged receipt) have identical distributions
(`Game.advantage = 0`) against every unbounded coercer. -/
theorem pedersen_receiptFreeness_advantage_zero (n : ℕ) (g : G) (t : ZMod q)
    (vReal vFake : Bool) (coercer : Ballot G Unit → Receipt (ZMod q) → Game) :
    let game : ReceiptFreenessGame (Fin n) Bool G (ZMod q) G Unit (ZMod q) G Unit :=
      ⟨pedersenBallotScheme (q := q) n g, t • g, vReal, vFake, pedersenFakeReceipt t, coercer⟩
    game.advantage = 0 := by
  intro game
  have hWorld : game.world false = game.world true := by
    simp only [ReceiptFreenessGame.world_false, ReceiptFreenessGame.world_true, game,
      pedersenBallotScheme, pedersenFakeReceipt, pmf_norm]
    let δ : ZMod q := (voteScalar (q := q) vReal - voteScalar (q := q) vFake) * t
    relabel_uniform ← (· + δ) with r
    have hbal : voteScalar (q := q) vFake • (t • g) + (r + δ) • g =
        voteScalar (q := q) vReal • (t • g) + r • g :=
      pedersen_trapdoor_eq g t (voteScalar (q := q) vReal) (voteScalar (q := q) vFake) r
    rw [hbal]
  rw [ReceiptFreenessGame.advantage_eq, hWorld, Game.advantage_self]

end HeliosAlgebra

/-! ### Concrete `ZMod 5` boundary and non-vacuity witnesses -/

section ConcreteZMod5Witnesses

/-- **Concrete `ZMod 5` check witnessing both sides of `ValidElGamalTally`**: over `ZMod 5`
(`g = 1`, `sk = 3`), an honestly encrypted 1-voter board satisfies `ValidElGamalTally`, while the
ballot-stuffing board encrypting `2 • 1` violates `ValidElGamalTally`. -/
theorem validElGamalTally_zmod5_both_sides :
    let g : ZMod 5 := 1
    let sk : ZMod 5 := 3
    let honestBoard := mkHeliosBoard (q := 5) g (sk • g) ![true] ![2]
    let honestRes := (heliosScheme (q := 5) 1 g).tally (sk • g) sk honestBoard
    let stuffed := ballotStuffingBoard (q := 5) g (sk • g)
    ValidElGamalTally (q := 5) g sk honestBoard honestRes ∧
      ¬ ValidElGamalTally (q := 5) g sk stuffed.1 stuffed.2 := by
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro g sk honestBoard honestRes stuffed
  refine ⟨⟨![true], fun i => ?_, ?_⟩,
    not_validElGamalTally_ballotStuffingBoard (ZMod.card 5) (by decide) hg sk⟩
  · fin_cases i
    simp only [honestBoard, mkHeliosBoard_entries, dec_enc]
  · exact helios_tally_correct g sk ![true] ![2]

/-- **Equal-tally `BallotPrivacyGame` attack witness (`Game.advantage = 1`)**: on `ZMod 5` with
equal-tally distinct profiles `![false, true]` and `![true, false]` (`tallyBool = 1` in both),
unmixed deterministic casting (`detBoardDist`, `r = 0`) is broken with exact `advantage = 1` by a
distinguisher that inspects `board.entries 0` (ignoring the tally). -/
theorem unmixedDetHelios_equalTally_ballotPrivacy_advantage_one :
    let g : ZMod 5 := 1
    let sk : ZMod 5 := 3
    let pk : ZMod 5 := sk • g
    let v₀ : Fin 2 → Bool := ![false, true]
    let v₁ : Fin 2 → Bool := ![true, false]
    let D : BulletinBoard (Fin 2) (Ciphertext (ZMod 5)) Unit → TallyResult (ZMod 5) Unit → Game :=
      fun board _ => PMF.pure (decide ((board.entries 0).payload = enc g pk (0 • g) (0 : ZMod 5)))
    let game : BallotPrivacyGame (Fin 2) Bool (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit
        (ZMod 5) (ZMod 5) Unit :=
      ⟨heliosScheme (q := 5) 2 g, pk, sk, v₀, v₁, detBoardDist (q := 5) g, D⟩
    tallyBool v₀ = tallyBool v₁ ∧ game.advantage = 1 := by
  intro g sk pk v₀ v₁ D game
  have hTally : tallyBool v₀ = tallyBool v₁ := by
    refine (exists_perm_of_tallyBool_eq v₀ v₁).mpr ⟨Equiv.swap (0 : Fin 2) 1, fun i => ?_⟩
    fin_cases i <;> rfl
  refine ⟨hTally, ?_⟩
  have hL : game.world false = PMF.pure true := by
    simp [game, BallotPrivacyGame.world_false, detBoardDist, D, v₀]
  have hne : enc g pk g (0 : ZMod 5) ≠ enc g pk (0 : ZMod 5) (0 : ZMod 5) := by
    intro h
    have hc₂ : (0 : ZMod 5) • pk + g = (0 : ZMod 5) • pk + (0 : ZMod 5) :=
      congrArg Ciphertext.c₂ h
    have h10 : (1 : ZMod 5) = 0 := by simpa [g] using add_left_cancel hc₂
    exact absurd h10 (by decide)
  have hR : game.world true = PMF.pure false := by
    simp [game, BallotPrivacyGame.world_true, detBoardDist, D, v₁, hne]
  rw [BallotPrivacyGame.advantage_eq, hL, hR]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- **Concrete `ZMod 5` non-vacuity witness for honest mixed `BallotPrivacyGame` (`< 1`)**: on the
exact same equal-tally profiles `![false, true]` vs `![true, false]` over `ZMod 5`, honest mixed
`heliosScheme 2 1` achieves `game.advantage = 0 < 1` against every distinguisher `D`. -/
theorem mixedHelios_equalTally_ballotPrivacy_nonvacuous
    (D : BulletinBoard (Fin 2) (Ciphertext (ZMod 5)) Unit → TallyResult (ZMod 5) Unit → Game) :
    let g : ZMod 5 := 1
    let sk : ZMod 5 := 3
    let v₀ : Fin 2 → Bool := ![false, true]
    let v₁ : Fin 2 → Bool := ![true, false]
    let game : BallotPrivacyGame (Fin 2) Bool (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit
        (ZMod 5) (ZMod 5) Unit :=
      ⟨heliosScheme (q := 5) 2 g, sk • g, sk, v₀, v₁, mixedBoardDist 5 g, D⟩
    game.advantage < 1 := by
  intro g sk v₀ v₁ game
  have hg : Function.Surjective fun c : ZMod 5 => c • g :=
    fun y => ⟨y, by simp only [g, smul_eq_mul, mul_one]⟩
  have hTally : tallyBool v₀ = tallyBool v₁ := by
    refine (exists_perm_of_tallyBool_eq v₀ v₁).mpr ⟨Equiv.swap (0 : Fin 2) 1, fun i => ?_⟩
    fin_cases i <;> rfl
  rw [mixedHelios_ballotPrivacy_advantage_zero hg sk hTally D]
  exact zero_lt_one

/-- **Concrete `ZMod 5` non-vacuity witness directly on `ReceiptFreenessGame` (`< 1`)**: over
`ZMod 5` (`g = 1`, trapdoor `t = 2`, `pk = 2`, `vReal = true ≠ false = vFake`),
`pedersenBallotScheme` with `pedersenFakeReceipt 2` satisfies:
1. `verifyReceipt` accepts both an honest cast of `vFake = false` and a forged opening of a cast
   for `vReal = true` (at concrete randomness `r = 3`), and
2. `ReceiptFreenessGame.advantage < 1` (`= 0 < 1`) against every unbounded coercer. -/
theorem receiptFreenessGame_nonvacuous_zmod5
    (coercer : Ballot (ZMod 5) Unit → Receipt (ZMod 5) → Game) :
    let g : ZMod 5 := 1
    let t : ZMod 5 := 2
    let scheme := pedersenBallotScheme (q := 5) 1 g
    let bFake : Ballot (ZMod 5) Unit := ⟨voteScalar (q := 5) false • (t • g) + (3 : ZMod 5) • g, ()⟩
    let bReal : Ballot (ZMod 5) Unit := ⟨voteScalar (q := 5) true • (t • g) + (3 : ZMod 5) • g, ()⟩
    let rForged : Receipt (ZMod 5) :=
      ⟨(3 : ZMod 5) + (voteScalar (q := 5) true - voteScalar (q := 5) false) * t⟩
    let game : ReceiptFreenessGame (Fin 1) Bool (ZMod 5) (ZMod 5) (ZMod 5) Unit (ZMod 5) (ZMod 5)
        Unit :=
      ⟨scheme, t • g, true, false, pedersenFakeReceipt (q := 5) t, coercer⟩
    scheme.verifyReceipt (t • g) false bFake ⟨3⟩ = true ∧
      scheme.verifyReceipt (t • g) false bReal rForged = true ∧
      game.advantage < 1 := by
  intro g t scheme bFake bReal rForged game
  have hVer := pedersen_verifyReceipt_real_and_fake (q := 5) 1 g t true false (3 : ZMod 5)
  refine ⟨hVer.1, hVer.2, ?_⟩
  rw [pedersen_receiptFreeness_advantage_zero 1 g t true false coercer]
  exact zero_lt_one

end ConcreteZMod5Witnesses

/-! ### Computational two-voter swapped-ballot privacy under `Encryption.INDCPA` and `DDH` -/

section ComputationalSwappedBallot

/-- Direct (unmixed) two-voter swapped-ballot election experiment: samples `(pk, sk) ← keyGen n`,
encrypts `(false, true)` when `bit = false` or `(true, false)` when `bit = true` (identical tally
`1` in both worlds), and invokes `adversary` on the framed triple `(pk, ct₀, ct₁)`. -/
@[expose] def swappedBallotPairGame
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let (pk, _) ← keyGen n
  let ct₀ ← encrypt n pk bit
  let ct₁ ← encrypt n pk (!bit)
  adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- First hybrid IND-CPA reduction swapping voter `0`'s ballot from `false` to `true` while holding
voter `1`'s ballot fixed at `true`. -/
@[expose] def swappedBallotHop₀
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) : Encryption.Adversary where
  choose _ pk := pure ⟨⟨false, true⟩, pk⟩
  guess n pk ct₀ := do
    let ct₁ ← encrypt n pk true
    adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- Second hybrid IND-CPA reduction swapping voter `1`'s ballot from `true` to `false` while
holding voter `0`'s ballot fixed at `true`. -/
@[expose] def swappedBallotHop₁
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) : Encryption.Adversary where
  choose _ pk := pure ⟨⟨true, false⟩, pk⟩
  guess n pk ct₁ := do
    let ct₀ ← encrypt n pk true
    adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- Efficiency certificate: `swappedBallotHop₀ encrypt adversary` is uniform strict PPT whenever
`encrypt` and `adversary` are PPT. -/
theorem isPPT_swappedBallotHop₀
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hA : Probability.IsPPT encBool adversary) :
    (swappedBallotHop₀ encrypt adversary).IsPPT :=
  ⟨(Encryption.encChoiceOut_mk_polyTime encBool (ComputableInPolyTime.const _)
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn,
    by realize_ppt [swappedBallotHop₀]⟩

/-- Efficiency certificate: `swappedBallotHop₁ encrypt adversary` is uniform strict PPT whenever
`encrypt` and `adversary` are PPT. -/
theorem isPPT_swappedBallotHop₁
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hA : Probability.IsPPT encBool adversary) :
    (swappedBallotHop₁ encrypt adversary).IsPPT :=
  ⟨(Encryption.encChoiceOut_mk_polyTime encBool (ComputableInPolyTime.const _)
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn,
    by realize_ppt [swappedBallotHop₁]⟩

/-- Concrete two-step hybrid bound for `swappedBallotPairGame`: distinguishing `(enc false,
enc true)` from `(enc true, enc false)` has advantage at most the sum of the IND-CPA advantages of
`swappedBallotHop₀` and `swappedBallotHop₁`. -/
theorem advantage_swappedBallotPairGame_le
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary false n))
        (ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary true n)) ≤
      Encryption.advantage
          (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)) n +
        Encryption.advantage
          (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)) n := by
  have h0 :
      ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary false n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)
          false n) := by
    simp only [swappedBallotPairGame, Encryption.game, Encryption.gameOn, swappedBallotHop₀,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  have hMid :
      ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)
          true n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)
          false n) := by
    simp only [Encryption.game, Encryption.gameOn, swappedBallotHop₀, swappedBallotHop₁,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
    pmf_swap
  have h1 :
      ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary true n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)
          true n) := by
    simp only [swappedBallotPairGame, Encryption.game, Encryption.gameOn, swappedBallotHop₁,
      Bool.not_true, ↓reduceIte, pmf_norm]
    pmf_swap
  rw [h0, h1]
  refine (Game.advantage_triangle _
    (ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary) true n))
    _).trans ?_
  exact add_le_add le_rfl (by rw [hMid])

/-- **Swapped-ballot privacy from `Encryption.INDCPA`**: for any PPT bit encryption scheme
satisfying `Encryption.INDCPA`, two voters swapping `(0, 1)` and `(1, 0)` produce computationally
indistinguishable bulletin boards against every uniform strict-PPT distinguisher. -/
theorem swappedBallotPair_indistinguishable_of_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hcpa : Encryption.INDCPA keyGen encrypt)
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (swappedBallotPairGame keyGen encrypt A false n))
      (fun A n => ProbComp.eval (swappedBallotPairGame keyGen encrypt A true n))
      (Probability.IsPPT encBool) := by
  intro adversary hA
  have _ := hcpa _ (isPPT_swappedBallotHop₀ henc hA)
  have _ := hcpa _ (isPPT_swappedBallotHop₁ henc hA)
  negligible using advantage_swappedBallotPairGame_le keyGen encrypt adversary

/-- **Computational two-voter Helios swapped-ballot privacy under `DDH`**: over any
`PrimeOrderGroupFamily` `F` and polynomial-time group schedule `d : ℕ → F.Desc`, `F.DDH` implies
that the direct ElGamal Helios bulletin board `(pk, ct₀, ct₁)` for votes `(0, 1)` is
computationally indistinguishable from `(1, 0)` against every uniform strict-PPT adversary. -/
theorem heliosTwoVoterSwap_indistinguishable_of_ddh {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (swappedBallotPairGame (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
          A false n))
      (fun A n => ProbComp.eval
        (swappedBallotPairGame (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
          A true n))
      (Probability.IsPPT encBool) :=
  swappedBallotPair_indistinguishable_of_indcpa
    (PrimeOrderGroupFamily.DDH.indcpa_elGamalBitEncryptProb hDDH)
    (F.isPPTOn_elGamalEncryptProb F.computableInPolyTime_encodeBit hd)

/-- Broken plaintext bit encryption sending `[b]` verbatim. -/
@[expose] def plaintextBitEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

/-- Uniform strict-PPT distinguisher for `swappedBallotPairGame` that extracts voter `0`'s
ciphertext `ct₀` from `(pk, ct₀, ct₁)` and outputs its leading bit. -/
@[expose] def swappedBallotPlaintextDistinguisher : ℕ → List Bool → ProbComp Bool :=
  fun _ inp => pure ((undelimit (dropDelimited inp)).headD false)

/-- Efficiency certificate: `swappedBallotPlaintextDistinguisher` is uniform strict PPT. -/
theorem isPPT_swappedBallotPlaintextDistinguisher :
    Probability.IsPPT encBool swappedBallotPlaintextDistinguisher := by
  realize_ppt [swappedBallotPlaintextDistinguisher]

/-- **Broken-encryption attack witness for `swappedBallotPairGame` (`Game.advantage = 1`)**: under
`plaintextBitEncrypt`, `swappedBallotPlaintextDistinguisher` distinguishes `(0, 1)` from `(1, 0)`
with exact advantage `1` at every security parameter `n`. -/
theorem swappedBallotPairGame_plaintext_advantage_one
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher false n))
      (ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher true n)) = 1 := by
  have hEval (b : Bool) :
      ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher b n) = PMF.pure b := by
    simp only [swappedBallotPairGame, plaintextBitEncrypt, swappedBallotPlaintextDistinguisher,
      pmf_norm, dropDelimited_encProd, undelimit_encProd_encBits, List.headD_cons, PMF.bind_const]
  rw [hEval false, hEval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

end ComputationalSwappedBallot

end Cslib.Crypto.Protocols.Voting.VerifiableVoting
