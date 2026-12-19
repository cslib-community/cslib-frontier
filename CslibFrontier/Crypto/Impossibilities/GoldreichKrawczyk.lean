/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk.HashVerifier
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Impossibilities.GoldreichOren
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.PolyTime

/-!
# Goldreich–Krawczyk Impossibility of 3-Round Black-Box Zero Knowledge

This module formalizes the strict-PPT Goldreich–Krawczyk impossibility step toward
[GoldreichKrawczyk1996]: any language `L` admitting a 3-round public-coin (prover-first:
`P₁ → commit`, `V → challenge`, `P₂ → response`, `V_dec(x, commit, challenge, response)`)
interactive proof system with positive completeness `c > 0`, negligible soundness (or sufficiently
small `q · s + 1 / |Challenge|`), and black-box computational zero knowledge against
polynomial-time keyed verifiers (`BlackBoxZeroKnowledge`) belongs to `BPP`. Consequently, no
language outside `BPP` has such a 3-round black-box zero-knowledge proof, and `NP` admits such
proofs with negligible soundness only if `NP ⊆ BPP`.

## Scope and limitations

`BlackBoxZeroKnowledge` restricts malicious verifiers to deterministic polynomial-time keyed
algorithms with polynomially bounded auxiliary input (matching [GoldreichKrawczyk1996]) and uses
uniform strict oracle-PPT simulators (`IsOraclePPTOn`) rather than expected-polynomial-time
simulators. Expected-polynomial-time simulation, non-black-box simulation, and ≥ 4-round protocols
are outside scope.

## Proof outline

Let `(V, P)` be a 3-round public-coin proof system for `L` with challenge length `chalLen n`
(challenge space size `2 ^ chalLen n`) and black-box simulator `S` (`IsOraclePPTOn`):

1. **Lazy-random-challenge `BPP` decider (`gkDecider`)**: On input `x`, run `S x` against the
   memoized lazy uniform challenge oracle (`cachedSamplerOracle` drawing uniform `chalLen |(enc x)|`
   bitstrings), obtain a transcript `tr = ⟨a, c, z⟩`, query the same lazy oracle once more on `a`
   to obtain `c_true`, and accept iff `V.verify x tr && decide (c = c_true)`. By
   `isPPTOn_runState_cachedSamplerOracle`, `gkDecider` is uniform strict PPT (`isPPTOn_gkDecider`).
2. **Soundness via query-index guessing (`gkCheatingProverAt`, `gkRandomIndexCheatingProver`,
   `gkUnqueriedProver`)**: Suppose `S x` makes at most `q` oracle queries.
   - Split accepting runs of `gkDecider` into *queried* (`a` was queried by `S x`) and *unqueried*
     (`a` was never queried by `S x`).
   - For each fresh-query index `i < q`, `gkCheatingProverAt S chalLen i` runs `S x` lazily up to
     its `(i + 1)`-th fresh query `a_i`, pauses `S`, forwards `a_i` to the honest verifier,
     injects the honest verifier's real uniform challenge `c*` into `S`, resumes `S` lazily to
     obtain `tr`, and sends `tr.response`. By exact coupling (`bind_splitAtFresh_resume`), the
     event that `tr.commit` was the `(i + 1)`-th fresh query and `gkDecider` accepts implies that
     the honest verifier accepts `gkCheatingProverAt`. Summing over `i : Fin q` bounds the queried
     acceptance probability by `q * s` (and by `q` times the acceptance probability of the
     random-index cheating prover `gkRandomIndexCheatingProver`).
   - On the unqueried event, `c_true` is drawn freshly after `S` outputs `tr`, so acceptance has
     probability at most `1 / 2 ^ chalLen |(enc x)|` and also at most the acceptance probability
     of the unqueried cheating prover `gkUnqueriedProver` (`≤ s`).
   - Together these yield both `Pr[gkDecider x] ≤ q * s + 1 / 2 ^ chalLen |(enc x)|`
     (`gkDecider_soundness_le_add_inv_card`) and `Pr[gkDecider x] ≤ (q + 1) * s`
     (`gkDecider_soundness_le_succ_mul`).
3. **Completeness via `(q + 1)`-wise independent polynomial-time hashing
   (`exists_polyHashKey_gkDecider_completeness_gap`)**: Let `m` bound the queries of `gkSimChecked`
   (`1 ≤ m`) and `L` bound their lengths, and choose a prime `p ≥ 2 ^ (L + 1)` (existing with
   `2 ^ M < p ≤ 2 ^ (M + 1)` by Bertrand's postulate). Consider the uniform polynomial-time keyed
   challenge verifier `gkPolyHashVerifier V` (evaluating a degree-`< m` polynomial over `ZMod p`
   via `evalPolyHashBits`) and the plain PPT distinguisher `gkPolyHashDistinguisher V`. By exact
   `m`-wise independence (`evalWithChallengeOracle_polynomialHash_eq_lazyChallenge`), averaging the
   simulated game over uniform `c : Fin m → ZMod p` matches `gkDecider` within `m * 2 ^ k / p`,
   while 1-wise marginal uniformity (`uniform_polynomialHash_eval_eq`) matches `V.honestAccept x P`
   within `2 ^ k / p` for any prover `P` regardless of message length. Choosing a maximizing key
   `c₀` yields a polynomially bounded auxiliary input `aux₀ = encodePolyHashKey c₀` bounding the
   completeness gap up to `(m + 1) * 2 ^ k / p`.
4. Combining completeness and soundness through `mem_BPP_of_isPPTOn_eventually_gap` yields
   `L ∈ BPP enc` (`mem_BPP_of_blackBoxZeroKnowledge`,
   `mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap`).

## Main definitions

* `Cslib.Crypto.Impossibilities.ThreeRoundTranscript`, `encThreeRoundTranscript`: 3-round
  protocol transcript `(commit, challenge, response)` with its structure encoding.
* `Cslib.Crypto.Impossibilities.ThreeRoundVerifier`, `ThreeRoundProver`, `ThreeRoundProof`:
  3-round public-coin interactive proof system with completeness `c` and soundness `s`.
* `Cslib.Crypto.Impossibilities.BlackBoxZeroKnowledge`: black-box computational zero knowledge
  with a single uniform strict oracle-PPT simulator against polynomial-time keyed challenge
  verifiers (with polynomially bounded auxiliary input) and plain uniform strict PPT distinguishers.
* `Cslib.Crypto.Impossibilities.gkPolyHashVerifier`, `gkPolyHashDistinguisher`: the polynomial-time
  `m`-wise independent hash verifier and corresponding transcript-verification distinguisher.
* `Cslib.Crypto.Impossibilities.gkSimChecked`, `gkDecider`, `gkCheatingProverAt`,
  `gkRandomIndexCheatingProver`, `gkUnqueriedProver`: the Goldreich–Krawczyk decider and
  cheating provers.

## Main results

* `Cslib.Crypto.Impossibilities.isPPTOn_gkDecider`: uniform strict PPT witness for `gkDecider`.
* `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_randomIndex`,
  `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_add_inv_card`,
  `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_succ_mul`: concrete quantitative soundness
  bounds.
* `Cslib.Crypto.Impossibilities.exists_polyHashKey_gkDecider_completeness_gap`: concrete
  polynomial-hash averaging completeness reduction.
* `Cslib.Crypto.Impossibilities.mem_BPP_of_blackBoxZeroKnowledge`,
  `Cslib.Crypto.Impossibilities.mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap`,
  `Cslib.Crypto.Impossibilities.not_exists_threeRound_blackBoxZeroKnowledge_of_not_mem_BPP`,
  `Cslib.Crypto.Impossibilities.NP_subset_BPP_of_forall_threeRound_blackBoxZeroKnowledge`:
  strict-PPT black-box zero-knowledge impossibility steps toward [GoldreichKrawczyk1996] and
  `NP ⊆ BPP` corollary.
* Non-vacuity and boundary/negative witnesses: `trivialThreeRoundProof`,
  `negligibleSoundness_trivialThreeRoundProof`, `blackBoxZeroKnowledge_trivial`,
  `prob_gkDecider_unqueried_eq_inv_card`, `not_threeRoundSound_alwaysAccept`,
  `not_blackBoxZeroKnowledge_nonBPP`.

## References

* [O. Goldreich, H. Krawczyk,
  *On the Composition of Zero-Knowledge Proof Systems*][GoldreichKrawczyk1996]
* [O. Goldreich,
  *Foundations of Cryptography (Fragments of a Book – Version 2.03)*][Goldreich1998Fragments],
  Definition 4.2.6 (p. 136), p. 145, and Definition 4.3.8 (pp. 151–152)
-/

public section

namespace Cslib.Crypto.Impossibilities

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 3-round public-coin interactive proof systems -/

/-- Transcript `(commit, challenge, response)` of a 3-round (prover-first) interactive proof:
the prover sends `commit`, the verifier sends `challenge`, and the prover sends `response`. -/
@[ext]
structure ThreeRoundTranscript where
  /-- First message sent from the prover to the verifier. -/
  commit : List Bool
  /-- Challenge message sent from the verifier to the prover. -/
  challenge : List Bool
  /-- Final response message sent from the prover to the verifier. -/
  response : List Bool

/-- Structure encoding of `ThreeRoundTranscript` as the framed triple
`(commit, challenge, response)`. -/
enc_structure encThreeRoundTranscript : ThreeRoundTranscript where
  commit : encBits, challenge : encBits, response : encBits

/-- A 3-round public-coin interactive verifier `(chalLen, verify)`:
on instance `x`, samples a uniform challenge bitstring `c` of length `chalLen |(enc x)|` after
receiving the prover's first message `a`, receives response `z`, and accepts iff
`verify x ⟨a, c, z⟩ = true`. -/
structure ThreeRoundVerifier {α : Type} (enc : α ↪ List Bool) where
  /-- Challenge bit-length as a function of `|(enc x)|`. -/
  chalLen : ℕ → ℕ
  /-- Deterministic verifier decision predicate `V_dec(x, a, c, z)`. -/
  verify : α → ThreeRoundTranscript → Bool
  /-- `chalLen` is computable in polynomial time in unary. -/
  polyTime_chalLen : ComputableInPolyTime chalLen encUnary encUnary
  /-- `verify` is computable in polynomial time on `(x, tr)`. -/
  polyTime_verify :
    ComputableInPolyTime (fun p : α × ThreeRoundTranscript => verify p.1 p.2)
      (encProd enc encThreeRoundTranscript) encBool

/-- A computationally unbounded randomized 3-round prover strategy `(P₁, P₂)`:
`firstMsg` samples `(commit, state)`, and `secondMsg state challenge` samples `response`. -/
structure ThreeRoundProver where
  /-- Private state retained by the prover between rounds 1 and 3. -/
  State : Type
  /-- First-round distribution over `(commit, state)`. -/
  firstMsg : PMF (List Bool × State)
  /-- Third-round response distribution given private state and verifier challenge. -/
  secondMsg : State → List Bool → PMF (List Bool)

/-- Returning a pure value makes no oracle query. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_pure {β : Type} (f : List Bool → List Bool) (a : β) :
    evalWithChallengeOracle f (pure a) = PMF.pure a := by
  simp [evalWithChallengeOracle]

/-- Sequencing oracle computations composes `evalWithChallengeOracle` via `PMF.bind`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_bind {β γ : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) (next : β → FunctionOracleComp Unit γ) :
    evalWithChallengeOracle f (prog >>= next) =
      (evalWithChallengeOracle f prog).bind fun b => evalWithChallengeOracle f (next b) := by
  simp [evalWithChallengeOracle]

/-- Postprocessing commutes with `evalWithChallengeOracle`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_map {β γ : Type} (f : List Bool → List Bool) (g : β → γ)
    (prog : FunctionOracleComp Unit β) :
    evalWithChallengeOracle f (g <$> prog) = (evalWithChallengeOracle f prog).map g := by
  simp [evalWithChallengeOracle]

/-- Querying a deterministic challenge oracle returns `f q.2`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_query (f : List Bool → List Bool) (q : Unit × List Bool) :
    evalWithChallengeOracle f (ProbOracleComp.query q) = PMF.pure (f q.2) := by
  simp [evalWithChallengeOracle]

namespace ThreeRoundVerifier

variable {α : Type} {enc : α ↪ List Bool}

/-- Distribution of transcripts in the honest 3-round interaction between `V` and prover `P` on
instance `x`: `P` sends `a`, `V` draws uniform `c` of length `V.chalLen |(enc x)|`, and `P` sends
`z`. -/
@[expose] noncomputable def honestTranscript (V : ThreeRoundVerifier enc) (x : α)
    (P : ThreeRoundProver) : PMF ThreeRoundTranscript :=
  P.firstMsg.bind fun p =>
    (BitString.uniformList (V.chalLen (enc x).length)).bind fun c =>
      (P.secondMsg p.2 c).map fun z => ⟨p.1, c, z⟩

/-- Boolean acceptance experiment (`Game`) of the honest verifier `V` interacting with `P`
on `x`. -/
@[expose] noncomputable def honestAccept (V : ThreeRoundVerifier enc) (x : α)
    (P : ThreeRoundProver) : Game :=
  (V.honestTranscript x P).map (V.verify x)

/-- Real transcript distribution when prover `P` interacts with the deterministic malicious
verifier returning challenge `f a` on first message `a`. -/
@[expose] noncomputable def realTranscriptWith (P : ThreeRoundProver)
    (f : List Bool → List Bool) : PMF ThreeRoundTranscript :=
  P.firstMsg.bind fun p =>
    (P.secondMsg p.2 (f p.1)).map fun z => ⟨p.1, f p.1, z⟩

/-- Real distinguishing game for prover `P`, PPT distinguisher `D`, and deterministic challenge
oracle `f`: generate a real transcript with `f`, then run `D` on the resulting transcript. -/
@[expose] noncomputable def realDistinguishGame (P : ThreeRoundProver)
    (D : ThreeRoundTranscript → ProbComp Bool) (f : List Bool → List Bool) : Game :=
  (realTranscriptWith P f).bind fun tr => ProbComp.eval (D tr)

/-- Simulated distinguishing game for black-box simulator `S`, PPT distinguisher `D`, and
deterministic challenge oracle `f`: run `S` with oracle `f`, then run `D` on the output
transcript. -/
@[expose] noncomputable def simDistinguishGame
    (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (D : ThreeRoundTranscript → ProbComp Bool) (f : List Bool → List Bool) : Game :=
  (evalWithChallengeOracle f S).bind fun tr => ProbComp.eval (D tr)

/-- Canonical verifier-consistency oracle postprocessor: given `(x, tr)`, queries the challenge
oracle on `tr.commit` (reading `V.chalLen |(enc x)|` bits) to get `c`, and accepts iff
`V.verify x tr && decide (tr.challenge = c)`. -/
@[expose] def verifyOracleDistinguisher (V : ThreeRoundVerifier enc) (x : α)
    (tr : ThreeRoundTranscript) : FunctionOracleComp Unit Bool := do
  let c ← List.take (V.chalLen (enc x).length) <$> ProbOracleComp.query ((), tr.commit)
  pure (V.verify x tr && decide (tr.challenge = c))

/-- `verifyOracleDistinguisher` is uniform strict oracle PPT in `(x, tr)`. -/
theorem isOraclePPTOn_verifyOracleDistinguisher (V : ThreeRoundVerifier enc) :
    IsOraclePPTOn (encProd enc encThreeRoundTranscript) encBool
      (fun p : α × ThreeRoundTranscript => V.verifyOracleDistinguisher p.1 p.2) := by
  have hcommit : ComputableInPolyTime (fun p : α × ThreeRoundTranscript => p.2.commit)
      (encProd enc encThreeRoundTranscript) encBits :=
    encThreeRoundTranscript_commit_polyTime (ComputableInPolyTime.snd _ _)
  have hchalLen :
      ComputableInPolyTime (fun p : α × ThreeRoundTranscript => V.chalLen (enc p.1).length)
        (encProd enc encThreeRoundTranscript) encUnary :=
    V.polyTime_chalLen.comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst _ _))
  have hquery : IsOraclePPTOn (encProd enc encThreeRoundTranscript) encBits
      (fun p : α × ThreeRoundTranscript =>
        List.take (V.chalLen (enc p.1).length) <$> ProbOracleComp.query ((), p.2.commit)) :=
    IsOraclePPTOn.query_take () hcommit hchalLen
  have hpost : ComputableInPolyTime
      (fun q : (α × ThreeRoundTranscript) × List Bool =>
        V.verify q.1.1 q.1.2 && decide (q.1.2.challenge = q.2))
      (encProd (encProd enc encThreeRoundTranscript) encBits) encBool := by
    have hv : ComputableInPolyTime (fun q : (α × ThreeRoundTranscript) × List Bool =>
        V.verify q.1.1 q.1.2)
        (encProd (encProd enc encThreeRoundTranscript) encBits) encBool :=
      V.polyTime_verify.comp (ComputableInPolyTime.fst _ _)
    have hch : ComputableInPolyTime (fun q : (α × ThreeRoundTranscript) × List Bool =>
        q.1.2.challenge)
        (encProd (encProd enc encThreeRoundTranscript) encBits) encBits :=
      encThreeRoundTranscript_challenge_polyTime
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.bool_and' hv
      (ComputableInPolyTime.decide_eq' hch (ComputableInPolyTime.snd _ _))
  exact hquery.map_with (f := fun p c => V.verify p.1 p.2 && decide (p.2.challenge = c)) hpost

end ThreeRoundVerifier

/-- A 3-round public-coin interactive proof system for a language `L : Set α` with completeness
`c : ℝ` and length-indexed soundness error `s : ℕ → ℝ` against unbounded provers. -/
structure ThreeRoundProof {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (c : ℝ) (s : ℕ → ℝ) where
  /-- The honest 3-round public-coin verifier. -/
  verifier : ThreeRoundVerifier enc
  /-- The honest prover family (possibly computationally unbounded and randomized). -/
  prover : α → ThreeRoundProver
  /-- Completeness: on every `x ∈ L`, the honest prover convinces `verifier` with probability at
  least `c`. -/
  complete : ∀ x ∈ L, c ≤ Pr[verifier.honestAccept x (prover x)]
  /-- Soundness: on every `x ∉ L`, every computationally unbounded 3-round prover convinces
  `verifier` with probability at most `s |(enc x)|`. -/
  sound : ∀ x ∉ L, ∀ P : ThreeRoundProver,
    Pr[verifier.honestAccept x P] ≤ s (enc x).length

/-- Negligible soundness for a 3-round proof system ([Goldreich1998Fragments], Definition 4.2.6,
p. 136): the length-indexed unbounded-prover soundness error `s n` is dominated by a `Negligible`
nonnegative sequence. -/
def ThreeRoundProof.NegligibleSoundness {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (_π : ThreeRoundProof enc L c s) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, s n ≤ (ε n : ℝ)

/-! ### Black-box computational zero knowledge -/

/-- **Black-box computational zero knowledge** (novel to this library; relates to
[GoldreichKrawczyk1996] and [Goldreich1998Fragments], p. 145 and Definition 4.3.8, pp. 151–152) for
a 3-round public-coin proof system `(V, prover)` on `L`: there exists a single uniform strict
oracle-PPT black-box simulator `S : α → FunctionOracleComp Unit ThreeRoundTranscript` such that for
every deterministic polynomial-time keyed cheating verifier
`Vstar : α → List Bool → List Bool → List Bool` outputting `V.chalLen |(enc x)|`-bit challenges,
every polynomially bounded auxiliary-input length bound `pAux`, every plain uniform strict PPT
distinguisher `D : α → List Bool → ThreeRoundTranscript → ProbComp Bool`, and every exponent
`k : ℕ`, eventually in `n = |(enc x)|`, every `x ∈ L` of length `n` and every auxiliary input `aux`
of length at most `pAux n` have distinguishing advantage at most `1 / (n + 1) ^ k`.

Malicious verifiers are restricted to deterministic polynomial-time keyed algorithms with
polynomial-length auxiliary input (matching [GoldreichKrawczyk1996]); simulators are uniform strict
PPT (`IsOraclePPTOn`) rather than expected polynomial time, and primary-source locator verification
of the black-box zero-knowledge definition remains pending. Plausible: satisfied with zero
advantage by `trivialThreeRoundProof` (`blackBoxZeroKnowledge_trivial`) and unconditionally
falsified on languages outside `BPP` (`not_blackBoxZeroKnowledge_nonBPP`). -/
def BlackBoxZeroKnowledge {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (V : ThreeRoundVerifier enc) (prover : α → ThreeRoundProver) : Prop :=
  ∃ S : α → FunctionOracleComp Unit ThreeRoundTranscript,
    IsOraclePPTOn enc encThreeRoundTranscript S ∧
    ∀ (Vstar : α → List Bool → List Bool → List Bool),
      ComputableInPolyTime (fun p : (α × List Bool) × List Bool => Vstar p.1.1 p.1.2 p.2)
        (encProd (encProd enc encBits) encBits) encBits →
      (∀ x aux a, (Vstar x aux a).length = V.chalLen (enc x).length) →
      ∀ (pAux : ℕ → ℕ), PolynomiallyBounded pAux →
        ∀ (D : α → List Bool → ThreeRoundTranscript → ProbComp Bool),
          IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
            (fun p => D p.1.1 p.1.2 p.2) →
          ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
            ∀ (x : α) (aux : List Bool),
              x ∈ L → (enc x).length = n → aux.length ≤ pAux n →
              Game.advantage
                (ThreeRoundVerifier.realDistinguishGame (prover x) (D x aux) (Vstar x aux))
                (ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux)) ≤
                (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ^ k

/-! ### The Goldreich–Krawczyk lazy-random-challenge BPP decider -/

/-- The oracle program run by `gkDecider`: execute the black-box simulator `S x` and then check
both `V.verify x tr` and consistency of `tr.challenge` with the challenge oracle on `tr.commit`. -/
@[expose] def gkSimChecked {α : Type} (enc : α ↪ List Bool) (V : ThreeRoundVerifier enc)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    FunctionOracleComp Unit Bool :=
  S x >>= V.verifyOracleDistinguisher x

/-- `gkSimChecked` is uniform strict oracle PPT in `x`. -/
theorem isOraclePPTOn_gkSimChecked {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) :
    IsOraclePPTOn enc encBool (gkSimChecked enc V S) :=
  hS.bind_with (V.isOraclePPTOn_verifyOracleDistinguisher)

/-- The Goldreich–Krawczyk uniform PPT decider: runs `gkSimChecked enc V S x` against the
memoized lazy uniform challenge oracle drawing `V.chalLen |(enc x)|`-bit challenges. -/
@[expose] noncomputable def gkDecider {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) : ProbComp Bool :=
  Prod.fst <$> ((gkSimChecked enc V S x).runState fun req =>
    cachedSamplerOracle (fun _ => true) (BitString.sampleList (V.chalLen (enc x).length))
      req.2).run []

/-- `gkDecider` is uniform strict PPT in `x`. -/
theorem isPPTOn_gkDecider {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) :
    IsPPTOn enc encBool (gkDecider enc V S) := by
  have hsample : IsPPTOn enc encBits (fun x => BitString.sampleList (V.chalLen (enc x).length)) :=
    (V.polyTime_chalLen.comp (ComputableInPolyTime.encoding_length enc)).sampleList
  have hrun := isPPTOn_runState_cachedSamplerOracle
    (valid := fun _ _ => true)
    (isOraclePPTOn_gkSimChecked V hS) ComputableInPolyTime.id'
    (ComputableInPolyTime.const true) hsample
  exact hrun.map (ComputableInPolyTime.fst _ _)

/-! ### Query-splitting coupling and Goldreich–Krawczyk cheating provers -/

/-- Outcome of lazily running a simulator up to its `(i + 1)`-th fresh oracle query. -/
inductive SplitResult (α : Type) where
  /-- The program terminated before making an `(i + 1)`-th fresh query. -/
  | done (out : α) (cache : List (List Bool × List Bool))
  /-- The program paused at its `(i + 1)`-th fresh query `commit`, with current `cache` and
  continuation `cont`. -/
  | paused (commit : List Bool) (cache : List (List Bool × List Bool))
      (cont : List Bool → FunctionOracleComp Unit α)

/-- Execute `prog` against `lazyChallengeHandler chalDist` until either `prog` halts or it makes
a fresh cache-miss query when `cache.length = i`, at which point it pauses and returns that query,
the current cache, and the continuation. -/
@[expose] noncomputable def splitAtFresh {α : Type} (chalDist : PMF (List Bool)) (i : ℕ) :
    FunctionOracleComp Unit α → List (List Bool × List Bool) → PMF (SplitResult α)
  | .pure a, cache => PMF.pure (.done a cache)
  | .liftBind (.inl n) cont, cache =>
      (ProbComp.unifOracle n).bind fun r => splitAtFresh chalDist i (cont r) cache
  | .liftBind (.inr ((), a)) cont, cache =>
      match cache.lookup a with
      | some c => splitAtFresh chalDist i (cont c) cache
      | none =>
          if cache.length = i then PMF.pure (.paused a cache cont)
          else chalDist.bind fun c => splitAtFresh chalDist i (cont c) ((a, c) :: cache)

/-- Resume a `SplitResult` by injecting challenge `cStar` into a paused execution (recording
`(a, cStar)` in the cache) and running the continuation lazily to completion. -/
@[expose] noncomputable def resumeSplit {α : Type} (chalDist : PMF (List Bool))
    (res : SplitResult α) (cStar : List Bool) :
    PMF (α × List (List Bool × List Bool)) :=
  match res with
  | .done out cache => PMF.pure (out, cache)
  | .paused a cache cont =>
      ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont cStar) ((a, cStar) :: cache)

/-- Exact coupling: splitting a lazy run at fresh query index `i` and injecting an independent
fresh challenge `cStar ← chalDist` has the exact same joint `(output, cache)` distribution as
running lazily from start to finish. -/
theorem bind_splitAtFresh_resume {α : Type} (chalDist : PMF (List Bool)) (i : ℕ)
    (prog : FunctionOracleComp Unit α) (cache : List (List Bool × List Bool)) :
    ((splitAtFresh chalDist i prog cache).bind fun res =>
        chalDist.bind fun cStar => resumeSplit chalDist res cStar) =
      ProbOracleComp.runWith (lazyChallengeHandler chalDist) prog cache := by
  induction prog generalizing cache with
  | pure a =>
    simp only [splitAtFresh, PMF.pure_bind, resumeSplit, PMF.bind_const]
    rfl
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      have hrun :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inl n) cont) cache =
            (ProbComp.unifOracle n).bind fun r =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont r) cache := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          ProbComp.eval_unifFin]
        rfl
      rw [hrun]
      simp only [splitAtFresh, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih r cache)
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have hrun :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inr ((), a)) cont) cache =
            (Cslib.memoize (fun _ => chalDist) a cache).bind fun p =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont p.1) p.2 := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.query ((), a) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rfl
      rw [hrun]
      simp only [splitAtFresh, Cslib.memoize]
      cases hlook : cache.lookup a with
      | some c =>
        simpa only [PMF.monad_pure_eq_pure, PMF.pure_bind] using ih c cache
      | none =>
        by_cases hlen : cache.length = i
        · simp only [ite_eq_left hlen, PMF.pure_bind, resumeSplit, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.bind_bind]
        · simp only [ite_eq_right hlen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind]
          exact congrArg (PMF.bind _) (funext fun c => ih c ((a, c) :: cache))

/-- Support invariant of `splitAtFresh`: starting with `cache.length ≤ i`, a `.done` result ends
with `cache'.length ≤ i` and a `.paused` result pauses at `cache'.length = i`. -/
private theorem mem_support_splitAtFresh {α : Type} (chalDist : PMF (List Bool)) (i : ℕ)
    (prog : FunctionOracleComp Unit α) (cache : List (List Bool × List Bool))
    (hcache : cache.length ≤ i) {res : SplitResult α}
    (hres : res ∈ (splitAtFresh chalDist i prog cache).support) :
    (∀ out cache', res = .done out cache' → cache'.length ≤ i) ∧
      (∀ a cache' cont, res = .paused a cache' cont → cache'.length = i) := by
  induction prog generalizing cache with
  | pure a =>
    simp only [splitAtFresh, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨fun _ _ h => by injection h with _ hc; rw [← hc]; exact hcache,
      fun _ _ _ h => nomatch h⟩
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      simp only [splitAtFresh, PMF.mem_support_bind_iff] at hres
      obtain ⟨r, _, hr⟩ := hres
      exact ih r cache hcache hr
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      simp only [splitAtFresh] at hres
      cases hlook : cache.lookup a with
      | some c =>
        simp only [hlook] at hres
        exact ih c cache hcache hres
      | none =>
        simp only [hlook] at hres
        by_cases hlen : cache.length = i
        · simp only [ite_eq_left hlen, PMF.mem_support_pure_iff] at hres
          subst hres
          exact ⟨(fun _ _ h => nomatch h),
            fun _ _ _ h => by injection h with _ hc _; rw [← hc]; exact hlen⟩
        · simp only [ite_eq_right hlen, PMF.mem_support_bind_iff] at hres
          obtain ⟨c, _, hc⟩ := hres
          exact ih c ((a, c) :: cache) (by simp; omega) hc

/-- Every lazy run of `lazyChallengeHandler` only appends new entries to the chronological list
`cache.reverse`. -/
private theorem cache_prefix_of_mem_support_lazy {α : Type}
    (chalDist : PMF (List Bool)) (prog : FunctionOracleComp Unit α)
    (cache : List (List Bool × List Bool)) {out : α} {cache' : List (List Bool × List Bool)}
    (hmem : (out, cache') ∈
      (ProbOracleComp.runWith (lazyChallengeHandler chalDist) prog cache).support) :
    ∃ extra, cache'.reverse = cache.reverse ++ extra := by
  refine ProbOracleComp.runWith_invariant (lazyChallengeHandler chalDist)
    (fun cur => ∃ extra, cur.reverse = cache.reverse ++ extra)
    ?_ prog cache ⟨[], by simp⟩ out cache' hmem
  rintro ⟨⟨⟩, a⟩ cur ⟨extra, hextra⟩ ans nxt hstep
  simp only [lazyChallengeHandler, Cslib.memoize] at hstep
  cases hlook : cur.lookup a with
  | some c =>
    simp only [hlook, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    rw [hstep.2]
    exact ⟨extra, hextra⟩
  | none =>
    simp only [hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    obtain ⟨c, _, _, rfl⟩ := hstep
    exact ⟨extra ++ [(a, c)], by simp [List.reverse_cons, hextra, List.append_assoc]⟩

/-- Every entry recorded by `lazyChallengeHandler (BitString.uniformList k)` from `[]` has a
challenge of length `k`. -/
private theorem length_snd_of_mem_support_lazy {α : Type} (k : ℕ)
    (prog : FunctionOracleComp Unit α) {out : α} {cache : List (List Bool × List Bool)}
    (hmem : (out, cache) ∈
      (ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList k)) prog []).support) :
    ∀ entry ∈ cache, entry.2.length = k := by
  refine ProbOracleComp.runWith_invariant (lazyChallengeHandler (BitString.uniformList k))
    (fun cur => ∀ entry ∈ cur, entry.2.length = k)
    ?_ prog [] (by simp) out cache hmem
  rintro ⟨⟨⟩, a⟩ cur hcur ans nxt hstep
  simp only [lazyChallengeHandler, Cslib.memoize] at hstep
  cases hlook : cur.lookup a with
  | some c =>
    simp only [hlook, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    rw [hstep.2]
    exact hcur
  | none =>
    simp only [hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    obtain ⟨c, hc, _, rfl⟩ := hstep
    intro entry hentry
    rcases List.mem_cons.mp hentry with rfl | hrest
    · exact BitString.length_of_mem_support_uniformList hc
    · exact hcur entry hrest

/-- The `i`-th fresh-query cheating prover `P*_i`: runs `S` lazily up to its `(i + 1)`-th fresh
query `a_i`, forwards `a_i` to the honest verifier, injects the honest verifier's challenge `c*`
into `S`, resumes `S` lazily to get `tr`, and outputs `tr.response`. -/
@[expose] noncomputable def gkCheatingProverAt
    (S : FunctionOracleComp Unit ThreeRoundTranscript) (chalLen i : ℕ) : ThreeRoundProver where
  State := SplitResult ThreeRoundTranscript
  firstMsg :=
    (splitAtFresh (BitString.uniformList chalLen) i S []).map fun res =>
      (match res with | .paused a _ _ => a | .done _ _ => [], res)
  secondMsg res cStar :=
    (resumeSplit (BitString.uniformList chalLen) res cStar).map fun p => p.1.response

/-- The Goldreich–Krawczyk random-query-index cheating prover `P*`: picks `i ←$ Fin q` uniformly
at random and runs `gkCheatingProverAt S chalLen i.val`. -/
@[expose] noncomputable def gkRandomIndexCheatingProver
    (S : FunctionOracleComp Unit ThreeRoundTranscript) (chalLen q : ℕ) (hq : 0 < q) :
    ThreeRoundProver where
  State := Fin q × SplitResult ThreeRoundTranscript
  firstMsg :=
    letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    (PMF.uniformOfFintype (Fin q)).bind fun idx =>
      (gkCheatingProverAt S chalLen idx.val).firstMsg.map fun p => (p.1, (idx, p.2))
  secondMsg st cStar :=
    (gkCheatingProverAt S chalLen st.1.val).secondMsg st.2 cStar

/-- The unqueried-transcript cheating prover: runs `S` lazily to completion, sends `tr.commit`,
and answers any honest verifier challenge with `tr.response`. -/
@[expose] noncomputable def gkUnqueriedProver
    (S : FunctionOracleComp Unit ThreeRoundTranscript) (chalLen : ℕ) : ThreeRoundProver where
  State := ThreeRoundTranscript
  firstMsg :=
    (ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList chalLen)) S []).map
      fun p => (p.1.commit, p.1)
  secondMsg tr _ := PMF.pure tr.response

/-! ### Concrete Goldreich–Krawczyk soundness bounds -/

/-- Named trace record coupling `splitAtFresh`, the fresh challenge `cStar`, and `resumeSplit`. -/
private structure SplitTrace where
  res : SplitResult ThreeRoundTranscript
  cStar : List Bool
  tr : ThreeRoundTranscript
  cache : List (List Bool × List Bool)

/-- Monotonicity of Boolean acceptance probability under a pointwise implication on the support of
a common distribution `μ`. -/
private theorem prob_map_le_of_support {γ : Type} (μ : PMF γ) (p q : γ → Bool)
    (h : ∀ g ∈ μ.support, p g = true → q g = true) :
    Pr[μ.map p] ≤ Pr[μ.map q] := by
  have hle : (μ.map p) true ≤ (μ.map q) true := by
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun g => ?_
    by_cases hg : g ∈ μ.support
    · by_cases hp : p g = true
      · simp [hp, h g hg hp]
      · simp [Bool.eq_false_iff.mpr hp]
    · have h0 : μ g = 0 := by simpa [PMF.mem_support_iff] using hg
      simp [h0]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- Unfolding `ProbComp.eval (gkDecider enc V S x)` into a lazy run of `S x` followed by the
final cache lookup / fresh-challenge consistency check. -/
private theorem eval_gkDecider_eq_bind {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    ProbComp.eval (gkDecider enc V S x) =
      (ProbOracleComp.runWith
          (lazyChallengeHandler (BitString.uniformList (V.chalLen (enc x).length)))
          (S x) []).bind fun ⟨tr, cache⟩ =>
        match cache.lookup tr.commit with
        | some c =>
            PMF.pure (V.verify x tr && decide (tr.challenge = c.take (V.chalLen (enc x).length)))
        | none =>
            (BitString.uniformList (V.chalLen (enc x).length)).map fun c =>
              V.verify x tr && decide (tr.challenge = c.take (V.chalLen (enc x).length)) := by
  have hcacheEq :
      (fun req : Unit × List Bool => fun cache =>
        ProbComp.eval (cachedSamplerOracle (fun _ => true)
          (BitString.sampleList (V.chalLen (enc x).length)) req.2 cache)) =
      lazyChallengeHandler (BitString.uniformList (V.chalLen (enc x).length)) := by
    funext ⟨⟨⟩, q⟩ cache
    simp [cachedSamplerOracle, lazyChallengeHandler, ProbComp.eval_memoize,
      BitString.eval_sampleList]
  simp only [gkDecider, gkSimChecked, ThreeRoundVerifier.verifyOracleDistinguisher,
    ProbComp.eval_map, ProbOracleComp.eval_runState, hcacheEq, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨tr, cache⟩ => ?_)
  simp only [lazyChallengeHandler, Cslib.memoize]
  cases hlook : cache.lookup tr.commit with
  | some c =>
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map, Prod.map_fst]
  | none =>
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.pure_map]
    rfl

/-- Per-index soundness bound: the event that `tr.commit` was introduced at fresh-query index `i`
and `tr` verifies with the cached challenge is bounded by
`Pr[V.honestAccept x (gkCheatingProverAt ...)]`. -/
private theorem prob_queried_at_le_cheatingProverAt {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) (i : ℕ) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    Pr[(ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []).map fun p =>
        V.verify x p.1 && decide (p.2.reverse[i]? = some (p.1.commit, p.1.challenge))] ≤
      Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i)] := by
  intro chalDist
  let joint : PMF SplitTrace :=
    (splitAtFresh chalDist i S []).bind fun res =>
      chalDist.bind fun cStar =>
        (resumeSplit chalDist res cStar).map fun p => ⟨res, cStar, p.1, p.2⟩
  have hlhs :
      (ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []).map
        (fun p => V.verify x p.1 && decide (p.2.reverse[i]? = some (p.1.commit, p.1.challenge))) =
      joint.map (fun t =>
        V.verify x t.tr && decide (t.cache.reverse[i]? = some (t.tr.commit, t.tr.challenge))) := by
    rw [← bind_splitAtFresh_resume chalDist i S []]
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hrhs :
      V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i) =
      joint.map (fun t =>
        V.verify x ⟨match t.res with | .paused a _ _ => a | .done _ _ => [],
          t.cStar, t.tr.response⟩) := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      gkCheatingProverAt, joint, chalDist, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  rw [hlhs, hrhs]
  refine prob_map_le_of_support joint _ _ fun t hmem hp => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hver, hidx⟩ := hp
  simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  obtain ⟨res', hres', cStar', _, ⟨tr', cache''⟩, hresum, rfl⟩ := hmem
  have hinv := mem_support_splitAtFresh chalDist i S [] (Nat.zero_le i) hres'
  cases res' with
  | done out cache_done =>
    have hlen_done : cache_done.length ≤ i := hinv.1 out cache_done rfl
    simp only [resumeSplit, PMF.mem_support_pure_iff, Prod.mk.injEq] at hresum
    dsimp only at hidx
    rw [hresum.2] at hidx
    have hlt : i < cache_done.reverse.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hidx
      simp at hidx
    simp only [List.length_reverse] at hlt
    omega
  | paused a cache_mid cont =>
    have hlen_mid : cache_mid.length = i := hinv.2 a cache_mid cont rfl
    simp only [resumeSplit] at hresum
    obtain ⟨extra, hextra⟩ := cache_prefix_of_mem_support_lazy chalDist (cont cStar')
      ((a, cStar') :: cache_mid) hresum
    have hget : cache''.reverse[i]? = some (a, cStar') := by
      rw [hextra, List.reverse_cons, List.append_assoc]
      have hmid_len : cache_mid.reverse.length = i := by simp [hlen_mid]
      rw [List.getElem?_append_right (by omega), hmid_len, Nat.sub_self]
      rfl
    rw [hget] at hidx
    injection hidx with hpair
    injection hpair with ha hc
    have htr_eq : ThreeRoundTranscript.mk a cStar' tr'.response = tr' := by
      cases tr'
      simp_all
    rwa [htr_eq]

/-- Membership in `cache` from a successful `List.lookup`. -/
private theorem mem_of_lookup_eq_some {cache : List (List Bool × List Bool)} {a c : List Bool}
    (hlook : cache.lookup a = some c) : (a, c) ∈ cache := by
  obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
  simp [hlist]

/-- Lookup membership implies existence of a chronological index `i : Fin q` in `cache.reverse`
when `cache.length ≤ q`. -/
private theorem exists_reverse_index_of_lookup {cache : List (List Bool × List Bool)}
    {a c : List Bool} {q : ℕ} (hlen : cache.length ≤ q) (hlook : cache.lookup a = some c) :
    ∃ i : Fin q, cache.reverse[i.val]? = some (a, c) := by
  have hmem : (a, c) ∈ cache.reverse := List.mem_reverse.mpr (mem_of_lookup_eq_some hlook)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hiq : i < q := by
    have : cache.reverse.length = cache.length := List.length_reverse
    omega
  exact ⟨⟨i, hiq⟩, by rw [List.getElem?_eq_getElem hi, hget]⟩

/-- Union bound over `Fin q` for a finite family of Boolean predicates on a distribution `μ`. -/
private theorem prob_map_le_sum_fin {γ : Type} (μ : PMF γ) (q : ℕ) (p : γ → Bool)
    (e : Fin q → γ → Bool)
    (h : ∀ g ∈ μ.support, p g = true → ∃ i : Fin q, e i g = true) :
    Pr[μ.map p] ≤ ∑ i : Fin q, Pr[μ.map (e i)] := by
  have hsum_tsum : ∀ (s : Finset (Fin q)) (f : Fin q → γ → ENNReal),
      ∑ i ∈ s, ∑' g, f i g = ∑' g, ∑ i ∈ s, f i g := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, ih, ← tsum_add]
  have hle_enn : (μ.map p) true ≤ ∑ i : Fin q, (μ.map (e i)) true := by
    simp only [PMF.map_apply]
    rw [hsum_tsum]
    refine tsum_le_tsum fun g => ?_
    by_cases hg : g ∈ μ.support
    · by_cases hp : p g = true
      · obtain ⟨i, hi⟩ := h g hg hp
        rw [ite_eq_left hp.symm]
        refine le_trans ?_
          (Finset.single_le_sum (fun (_ : Fin q) _ => (zero_le : (0 : ENNReal) ≤ _))
            (Finset.mem_univ i))
        simp [hi]
      · simp [Bool.eq_false_iff.mpr hp]
    · have h0 : μ g = 0 := by simpa [PMF.mem_support_iff] using hg
      simp [h0]
  have hreal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i _ => PMF.apply_ne_top _ _) hle_enn
  rw [ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _] at hreal
  exact hreal

/-- Split `Pr[gkDecider x]` into the queried-commitment term and the unqueried-commitment term. -/
private theorem prob_gkDecider_eq_queried_add_unqueried {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) (S x) []
    Pr[gkDecider enc V S x] =
      Pr[(runS.map fun p =>
          match p.2.lookup p.1.commit with
          | some c => V.verify x p.1 && decide (p.1.challenge = c)
          | none => false : Game)] +
      Pr[(runS.bind fun p =>
          match p.2.lookup p.1.commit with
          | some _ => PMF.pure false
          | none =>
            chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c) : Game)] := by
  intro chalDist runS
  have heq :
      (ProbComp.eval (gkDecider enc V S x)) true =
        (runS.map fun p =>
            match p.2.lookup p.1.commit with
            | some c => V.verify x p.1 && decide (p.1.challenge = c)
            | none => false) true +
        (runS.bind fun p =>
            match p.2.lookup p.1.commit with
            | some _ => PMF.pure false
            | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true := by
    rw [eval_gkDecider_eq_bind enc V S x, PMF.bind_apply, PMF.map_apply, PMF.bind_apply,
      ← tsum_add]
    refine tsum_congr fun ⟨tr, cache⟩ => ?_
    by_cases hmem : (tr, cache) ∈ runS.support
    · cases hlook : cache.lookup tr.commit with
      | some c =>
        have hc_len : c.length = V.chalLen (enc x).length :=
          length_snd_of_mem_support_lazy _ (S x) hmem (tr.commit, c)
            (mem_of_lookup_eq_some hlook)
        simp only [hlook, List.take_of_length_le hc_len.le, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, mul_zero, add_zero]
        by_cases hb : (V.verify x tr && decide (tr.challenge = c)) = true
        · simp [runS, chalDist, hb]
        · simp [Bool.eq_false_iff.mpr hb]
      | none =>
        simp only [hlook, Bool.true_eq_false, ↓reduceIte, zero_add]
        refine congrArg (runS (tr, cache) * ·) ?_
        simp only [PMF.map_apply, chalDist]
        refine tsum_congr fun c => ?_
        by_cases hc : c ∈ chalDist.support
        · have hc_len : c.length = V.chalLen (enc x).length :=
            BitString.length_of_mem_support_uniformList hc
          rw [List.take_of_length_le hc_len.le]
        · have h0 : chalDist c = 0 := by simpa [PMF.mem_support_iff] using hc
          simp only [chalDist] at h0
          simp [h0]
    · have h0 : runS (tr, cache) = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp only [runS, chalDist] at h0 ⊢
      simp [h0]
  rw [heq, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

/-- Upper bound on the queried-commitment term by the sum over `i : Fin q` of the cheating provers
`gkCheatingProverAt`. -/
private theorem prob_queried_le_sum_cheatingProverAt {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) {q : ℕ} (hQ : S.IsQueryBounded q) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[(runS.map fun p =>
        match p.2.lookup p.1.commit with
        | some c => V.verify x p.1 && decide (p.1.challenge = c)
        | none => false : Game)] ≤
      ∑ i : Fin q,
        Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i.val)] := by
  intro chalDist runS
  have hlen_bound : ∀ p ∈ runS.support, p.2.length ≤ q := by
    intro p hp
    have hmem_state : p ∈ (ProbComp.eval ((S.runState fun req =>
        cachedSamplerOracle (fun _ => true) (BitString.sampleList (V.chalLen (enc x).length))
          req.2).run [])).support := by
      rw [ProbOracleComp.eval_runState]
      have heq : (fun req : Unit × List Bool => fun cache =>
          ProbComp.eval (cachedSamplerOracle (fun _ => true)
            (BitString.sampleList (V.chalLen (enc x).length)) req.2 cache)) =
          lazyChallengeHandler chalDist := by
        funext ⟨⟨⟩, a⟩ cache
        simp [cachedSamplerOracle, lazyChallengeHandler, chalDist, ProbComp.eval_memoize,
          BitString.eval_sampleList]
      rwa [heq]
    exact length_le_of_mem_runState_cachedSamplerOracle hQ hmem_state
  refine (prob_map_le_sum_fin runS q _
      (fun (i : Fin q) p =>
        V.verify x p.1 && decide (p.2.reverse[i.val]? = some (p.1.commit, p.1.challenge)))
      fun ⟨tr, cache⟩ hmem hp => ?_).trans
    (Finset.sum_le_sum fun i _ => prob_queried_at_le_cheatingProverAt enc V S x i.val)
  cases hlook : cache.lookup tr.commit with
  | none => simp [hlook] at hp
  | some c =>
    simp only [hlook, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hver, rfl⟩ := hp
    obtain ⟨i, hi⟩ := exists_reverse_index_of_lookup (hlen_bound (tr, cache) hmem) hlook
    exact ⟨i, by simp [hver, hi]⟩

/-- The unqueried-commitment acceptance probability is at most `1 / 2 ^ chalLen |(enc x)|`. -/
private theorem prob_unqueried_le_inv_card {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)] ≤
      1 / (2 : ℝ) ^ V.chalLen (enc x).length := by
  intro chalDist runS
  have hle_enn :
      (runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true ≤
      ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by
    rw [PMF.bind_apply]
    calc ∑' p, runS p * (match p.2.lookup p.1.commit with
            | some _ => PMF.pure false
            | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true
        ≤ ∑' p, runS p * ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by
          refine tsum_le_tsum fun ⟨tr, cache⟩ => mul_le_mul' le_rfl ?_
          cases cache.lookup tr.commit with
          | some _ => simp
          | none =>
            rw [PMF.map_apply]
            have hstep1 :
                (∑' c, @ite ENNReal (true = (V.verify x tr && decide (tr.challenge = c)))
                    (Classical.propDecidable _) (chalDist c) 0) ≤
                  ∑' c, if tr.challenge = c then chalDist c else 0 := by
              refine tsum_le_tsum fun c => ?_
              by_cases h : tr.challenge = c
              · rw [ite_eq_left h]
                split_ifs <;> simp
              · simp [h]
            have hstep2 : (∑' c, if tr.challenge = c then chalDist c else 0) =
                chalDist tr.challenge := by
              rw [tsum_eq_single tr.challenge] <;> simp
            have hstep3 : chalDist tr.challenge ≤
                ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by
              simp only [chalDist, BitString.uniformList_apply]
              split_ifs <;> simp
            exact (hstep1.trans_eq hstep2).trans hstep3
      _ = (∑' p, runS p) * ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := ENNReal.tsum_mul_right
      _ = ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by rw [runS.tsum_coe, one_mul]
  have hfin : ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ ≠ ⊤ := by simp
  have hreal := ENNReal.toReal_mono hfin hle_enn
  simpa [ENNReal.toReal_inv, one_div] using hreal

/-- The unqueried-commitment acceptance probability is also bounded by the acceptance probability of
`gkUnqueriedProver`. -/
private theorem prob_unqueried_le_unqueriedProver {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)] ≤
      Pr[V.honestAccept x (gkUnqueriedProver S (V.chalLen (enc x).length))] := by
  intro chalDist runS
  let joint : PMF ((ThreeRoundTranscript × List (List Bool × List Bool)) × List Bool) :=
    runS.bind fun p => chalDist.map fun c => (p, c)
  have hlhs :
      (runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) =
      joint.map fun q =>
        match q.1.2.lookup q.1.1.commit with
        | some _ => false
        | none => V.verify x q.1.1 && decide (q.1.1.challenge = q.2) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    cases p.2.lookup p.1.commit with
    | some _ =>
      simp only [PMF.map, Function.comp_def, PMF.bind_const]
    | none => rfl
  have hrhs :
      V.honestAccept x (gkUnqueriedProver S (V.chalLen (enc x).length)) =
      joint.map fun q => V.verify x ⟨q.1.1.commit, q.2, q.1.1.response⟩ := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      gkUnqueriedProver, joint, runS, chalDist, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rfl
  rw [hlhs, hrhs]
  refine prob_map_le_of_support joint _ _ fun ⟨⟨tr, cache⟩, c⟩ _ hp => ?_
  cases hlook : cache.lookup tr.commit with
  | some _ => simp [hlook] at hp
  | none =>
    simp only [hlook, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hver, hceq⟩ := hp
    have htr : ThreeRoundTranscript.mk tr.commit c tr.response = tr := by
      cases tr
      simp_all
    rwa [htr]

/-- Acceptance probability of the random-index cheating prover `gkRandomIndexCheatingProver` is the
average of `gkCheatingProverAt` over `i : Fin q`. -/
theorem prob_honestAccept_gkRandomIndexCheatingProver {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) *
        Pr[V.honestAccept x (gkRandomIndexCheatingProver S (V.chalLen (enc x).length) q hq)] =
      ∑ i : Fin q,
        Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i.val)] := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have heq :
      (V.honestAccept x (gkRandomIndexCheatingProver S (V.chalLen (enc x).length) q hq)) true =
        (q : ENNReal)⁻¹ *
          ∑ i : Fin q,
            (V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i.val)) true := by
    have hbind :
        V.honestAccept x (gkRandomIndexCheatingProver S (V.chalLen (enc x).length) q hq) =
          (PMF.uniformOfFintype (Fin q)).bind fun idx =>
            V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) idx.val) := by
      simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
        gkRandomIndexCheatingProver, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
    rw [hbind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PMF.uniformOfFintype_apply]
  have hreal :
      Pr[V.honestAccept x (gkRandomIndexCheatingProver S (V.chalLen (enc x).length) q hq)] =
        (q : ℝ)⁻¹ *
          ∑ i : Fin q,
            Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i.val)] := by
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  rw [hreal, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]

/-- **Concrete Goldreich–Krawczyk soundness bound via random-index cheating prover**:
for any `q > 0` with `(S x).IsQueryBounded q`,
`Pr[gkDecider enc V S x] ≤ q * Pr[honestAccept x P*] + 1 / 2 ^ chalLen |(enc x)|`. -/
theorem gkDecider_soundness_le_randomIndex {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) {q : ℕ} (hq : 0 < q) (hQ : (S x).IsQueryBounded q) :
    Pr[gkDecider enc V S x] ≤
      (q : ℝ) *
        Pr[V.honestAccept x (gkRandomIndexCheatingProver (S x) (V.chalLen (enc x).length) q hq)] +
        1 / (2 : ℝ) ^ V.chalLen (enc x).length := by
  rw [prob_gkDecider_eq_queried_add_unqueried, prob_honestAccept_gkRandomIndexCheatingProver]
  exact add_le_add (prob_queried_le_sum_cheatingProverAt enc V (S x) x hQ)
    (prob_unqueried_le_inv_card enc V (S x) x)

/-- **Concrete Goldreich–Krawczyk soundness bound (`q · s + 1 / |Challenge|`)**:
if `x ∉ L` and `(S x).IsQueryBounded q`, then
`Pr[gkDecider enc V S x] ≤ q * s |(enc x)| + 1 / 2 ^ chalLen |(enc x)|`. -/
theorem gkDecider_soundness_le_add_inv_card {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) {x : α} (hx : x ∉ L)
    {q : ℕ} (hQ : (S x).IsQueryBounded q) :
    Pr[gkDecider enc π.verifier S x] ≤
      (q : ℝ) * s (enc x).length + 1 / (2 : ℝ) ^ π.verifier.chalLen (enc x).length := by
  rw [prob_gkDecider_eq_queried_add_unqueried]
  have h1 :
      ∑ i : Fin q,
          Pr[π.verifier.honestAccept x
            (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)] ≤
        (q : ℝ) * s (enc x).length := by
    calc ∑ i : Fin q,
            Pr[π.verifier.honestAccept x
              (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)]
        ≤ ∑ _i : Fin q, s (enc x).length :=
          Finset.sum_le_sum fun i _ => π.sound x hx _
      _ = (q : ℝ) * s (enc x).length := by simp
  exact add_le_add ((prob_queried_le_sum_cheatingProverAt enc π.verifier (S x) x hQ).trans h1)
    (prob_unqueried_le_inv_card enc π.verifier (S x) x)

/-- **Concrete Goldreich–Krawczyk soundness bound (`(q + 1) · s`)**:
bounding the unqueried branch by `gkUnqueriedProver` yields
`Pr[gkDecider enc V S x] ≤ (q + 1) * s |(enc x)|` without any lower bound on `chalLen`. -/
theorem gkDecider_soundness_le_succ_mul {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) {x : α} (hx : x ∉ L)
    {q : ℕ} (hQ : (S x).IsQueryBounded q) :
    Pr[gkDecider enc π.verifier S x] ≤ ((q + 1 : ℕ) : ℝ) * s (enc x).length := by
  rw [prob_gkDecider_eq_queried_add_unqueried]
  have h1 :
      ∑ i : Fin q,
          Pr[π.verifier.honestAccept x
            (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)] ≤
        (q : ℝ) * s (enc x).length := by
    calc ∑ i : Fin q,
            Pr[π.verifier.honestAccept x
              (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)]
        ≤ ∑ _i : Fin q, s (enc x).length := Finset.sum_le_sum fun i _ => π.sound x hx _
      _ = (q : ℝ) * s (enc x).length := by simp
  have h2 := (prob_unqueried_le_unqueriedProver enc π.verifier (S x) x).trans (π.sound x hx _)
  have h3 := add_le_add
    ((prob_queried_le_sum_cheatingProverAt enc π.verifier (S x) x hQ).trans h1) h2
  push_cast
  linarith

/-! ### Polynomial-hash keyed verifier and completeness reduction -/

/-- Uniform deterministic polynomial-time keyed cheating verifier evaluating the polynomial hash
keyed by `aux` and emitting `V.chalLen |(enc x)|` challenge bits. -/
@[expose] def gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux a : List Bool) : List Bool :=
  evalPolyHashBits (V.chalLen (enc x).length) aux a

/-- `gkPolyHashVerifier` always outputs a challenge of length `V.chalLen |(enc x)|`. -/
@[simp, scoped grind =]
theorem length_gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux a : List Bool) :
    (gkPolyHashVerifier V x aux a).length = V.chalLen (enc x).length :=
  length_evalPolyHashBits _ _ _

/-- `gkPolyHashVerifier` is polynomial-time computable in `((x, aux), a)`. -/
theorem computableInPolyTime_gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) :
    ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool => gkPolyHashVerifier V p.1.1 p.1.2 p.2)
      (encProd (encProd enc encBits) encBits) encBits := by
  have hc : ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool => V.chalLen (enc p.1.1).length)
      (encProd (encProd enc encBits) encBits) encUnary :=
    V.polyTime_chalLen.comp ((ComputableInPolyTime.encoding_length enc).comp
      ((ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _)))
  have haux : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.2)
      (encProd (encProd enc encBits) encBits) encBits :=
    (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst _ _)
  exact computableInPolyTime_evalPolyHashBits hc haux (ComputableInPolyTime.snd _ _)

/-- Plain PPT distinguisher checking both `V.verify x tr` and consistency of `tr.challenge` with
`gkPolyHashVerifier V x aux tr.commit` (no oracle access required). -/
@[expose] def gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux : List Bool) (tr : ThreeRoundTranscript) :
    ProbComp Bool :=
  pure (V.verify x tr && decide (tr.challenge = gkPolyHashVerifier V x aux tr.commit))

/-- `gkPolyHashDistinguisher` is uniform strict PPT in `((x, aux), tr)`. -/
theorem isPPTOn_gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) :
    IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
      (fun p => gkPolyHashDistinguisher V p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd enc encBits) encThreeRoundTranscript
  have hx : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript => p.1.1)
      E enc :=
    (ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _)
  have haux : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript => p.1.2)
      E encBits :=
    (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst _ _)
  have htr : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript => p.2)
      E encThreeRoundTranscript :=
    ComputableInPolyTime.snd _ _
  have hv : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      V.verify p.1.1 p.2) E encBool :=
    V.polyTime_verify.comp (hx.prod htr)
  have hch : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      p.2.challenge) E encBits :=
    encThreeRoundTranscript_challenge_polyTime htr
  have hcom : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      p.2.commit) E encBits :=
    encThreeRoundTranscript_commit_polyTime htr
  have hc : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      V.chalLen (enc p.1.1).length) E encUnary :=
    V.polyTime_chalLen.comp ((ComputableInPolyTime.encoding_length enc).comp hx)
  have hhash : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      gkPolyHashVerifier V p.1.1 p.1.2 p.2.commit) E encBits :=
    computableInPolyTime_evalPolyHashBits hc haux hcom
  have hdec : ComputableInPolyTime (fun p : (α × List Bool) × ThreeRoundTranscript =>
      V.verify p.1.1 p.2 &&
        decide (p.2.challenge = gkPolyHashVerifier V p.1.1 p.1.2 p.2.commit)) E encBool :=
    ComputableInPolyTime.bool_and' hv (ComputableInPolyTime.decide_eq' hch hhash)
  exact hdec.isPPTOn

private theorem realDistinguishGame_gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver) (x : α) (aux : List Bool) :
    ThreeRoundVerifier.realDistinguishGame P (gkPolyHashDistinguisher V x aux)
        (gkPolyHashVerifier V x aux) =
      (ThreeRoundVerifier.realTranscriptWith P (gkPolyHashVerifier V x aux)).map (V.verify x) := by
  simp only [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
    gkPolyHashDistinguisher, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def, decide_true, Bool.and_true]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rw [PMF.map]
  rfl

private theorem simDistinguishGame_gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) (aux : List Bool) :
    ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x aux)
        (gkPolyHashVerifier V x aux) =
      evalWithChallengeOracle (gkPolyHashVerifier V x aux) (gkSimChecked enc V S x) := by
  simp only [ThreeRoundVerifier.simDistinguishGame, gkSimChecked,
    ThreeRoundVerifier.verifyOracleDistinguisher, gkPolyHashDistinguisher,
    evalWithChallengeOracle_bind, evalWithChallengeOracle_map, evalWithChallengeOracle_query,
    evalWithChallengeOracle_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun tr => ?_)
  rw [List.take_of_length_le (length_gkPolyHashVerifier V x aux tr.commit).le]

private theorem advantage_honestAccept_polyHash_avg_le {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver) (x : α)
    {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    let k := V.chalLen (enc x).length
    (Game.advantage (V.honestAccept x P)
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.realDistinguishGame P
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) : ℝ) ≤
      (2 : ℝ) ^ k / p := by
  intro k
  have havg :
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.realDistinguishGame P
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) =
      P.firstMsg.bind fun pr =>
        (zmodLowBitsDist p k).bind fun ch =>
          (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩ := by
    simp only [realDistinguishGame_gkPolyHashDistinguisher, ThreeRoundVerifier.realTranscriptWith,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun pr => ?_)
    rw [← uniform_polynomialHash_eval_eq (p := p) hm k pr.1, PMF.bind_map]
    rfl
  have hhon : V.honestAccept x P =
      P.firstMsg.bind fun pr =>
        (BitString.uniformList k).bind fun ch =>
          (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩ := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  rw [hhon, havg]
  let ε : ℝ≥0 := ⟨(2 : ℝ) ^ k / p, by positivity⟩
  refine NNReal.coe_le_coe.mpr (Game.advantage_bind_le_nnreal P.firstMsg _ _ (ε := ε) fun pr => ?_)
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, abs_sub_comm]
  exact abs_bind_zmodLowBitsDist_sub_uniformList
    (fun ch => (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩)

private theorem advantage_polyHash_sim_avg_gkDecider_le {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α)
    {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (hQ : (gkSimChecked enc V S x).IsQueryBounded m)
    (hL : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2.length ≤ L)) :
    let k := V.chalLen (enc x).length
    (Game.advantage
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.simDistinguishGame (S x)
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c)))
      (ProbComp.eval (gkDecider enc V S x)) : ℝ) ≤
      (m : ℝ) * ((2 : ℝ) ^ k / p) := by
  intro k
  have hsim :
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.simDistinguishGame (S x)
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) =
      (ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k))
        (gkSimChecked enc V S x) []).map Prod.fst := by
    simp only [simDistinguishGame_gkPolyHashDistinguisher]
    exact evalWithChallengeOracle_polynomialHash_eq_lazyChallenge hp (gkSimChecked enc V S x) hQ hL
  have hdec : ProbComp.eval (gkDecider enc V S x) =
      (ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList k))
        (gkSimChecked enc V S x) []).map Prod.fst := by
    have hcacheEq :
        (fun req : Unit × List Bool => fun cache =>
          ProbComp.eval (cachedSamplerOracle (fun _ => true)
            (BitString.sampleList k) req.2 cache)) =
        lazyChallengeHandler (BitString.uniformList k) := by
      funext ⟨⟨⟩, a⟩ cache
      simp [cachedSamplerOracle, lazyChallengeHandler, ProbComp.eval_memoize,
        BitString.eval_sampleList]
    simp only [gkDecider, ProbComp.eval_map, ProbOracleComp.eval_runState, k, hcacheEq]
  rw [hsim, hdec]
  exact advantage_runWith_lazyChallenge_zmod_le (gkSimChecked enc V S x) hQ []

/-- **Concrete Goldreich–Krawczyk polynomial-hash completeness reduction**: for any `m`-query-
bounded `gkSimChecked` (`1 ≤ m`) with queries of length at most `L` and any prime `p ≥ 2 ^ (L + 1)`,
there exists a degree-`< m` polynomial key `c₀ : Fin m → ZMod p` whose polynomial-time keyed
verifier `gkPolyHashVerifier V` and plain PPT distinguisher `gkPolyHashDistinguisher V` witness any
completeness gap of `gkDecider` up to `(m + 1) * 2 ^ (V.chalLen |(enc x)|) / p`. -/
theorem exists_polyHashKey_gkDecider_completeness_gap {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α)
    {p m L : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hp : 2 ^ (L + 1) ≤ p)
    (hQ : (gkSimChecked enc V S x).IsQueryBounded m)
    (hL : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2.length ≤ L)) :
    ∃ c₀ : Fin m → ZMod p,
      let aux := encodePolyHashKey c₀
      Pr[V.honestAccept x P] - Pr[gkDecider enc V S x] ≤
        (Game.advantage
          (ThreeRoundVerifier.realDistinguishGame P (gkPolyHashDistinguisher V x aux)
            (gkPolyHashVerifier V x aux))
          (ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x aux)
            (gkPolyHashVerifier V x aux)) : ℝ) +
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ V.chalLen (enc x).length / p) := by
  let realG (c : Fin m → ZMod p) : Game :=
    ThreeRoundVerifier.realDistinguishGame P (gkPolyHashDistinguisher V x (encodePolyHashKey c))
      (gkPolyHashVerifier V x (encodePolyHashKey c))
  let simG (c : Fin m → ZMod p) : Game :=
    ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x (encodePolyHashKey c))
      (gkPolyHashVerifier V x (encodePolyHashKey c))
  obtain ⟨c₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin m → ZMod p => Game.advantage (realG c) (simG c)) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  let μ := PMF.uniformOfFintype (Fin m → ZMod p)
  have h1 := advantage_honestAccept_polyHash_avg_le V P x (p := p) hm
  have h2 : (Game.advantage (μ.bind realG) (μ.bind simG) : ℝ) ≤
      (Game.advantage (realG c₀) (simG c₀) : ℝ) :=
    NNReal.coe_le_coe.mpr (Game.advantage_bind_le_nnreal μ realG simG fun c =>
      hmax c (Finset.mem_univ c))
  have h3 := advantage_polyHash_sim_avg_gkDecider_le V S x hp hQ hL
  have htri1 : (Game.advantage (V.honestAccept x P) (μ.bind simG) : ℝ) ≤
      (Game.advantage (V.honestAccept x P) (μ.bind realG) : ℝ) +
        (Game.advantage (μ.bind realG) (μ.bind simG) : ℝ) := by
    exact_mod_cast Game.advantage_triangle (V.honestAccept x P) (μ.bind realG) (μ.bind simG)
  have htri2 : (Game.advantage (V.honestAccept x P) (ProbComp.eval (gkDecider enc V S x)) : ℝ) ≤
      (Game.advantage (V.honestAccept x P) (μ.bind simG) : ℝ) +
        (Game.advantage (μ.bind simG) (ProbComp.eval (gkDecider enc V S x)) : ℝ) := by
    exact_mod_cast Game.advantage_triangle (V.honestAccept x P) (μ.bind simG)
      (ProbComp.eval (gkDecider enc V S x))
  have hdiff : Pr[V.honestAccept x P] - Pr[gkDecider enc V S x] ≤
      (Game.advantage (V.honestAccept x P) (ProbComp.eval (gkDecider enc V S x)) : ℝ) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    exact le_abs_self _
  have hcast : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ V.chalLen (enc x).length / p) =
      (2 : ℝ) ^ V.chalLen (enc x).length / p +
        (m : ℝ) * ((2 : ℝ) ^ V.chalLen (enc x).length / p) := by
    push_cast
    ring
  linarith

/-- Helper: when `p > 2 ^ (k + m + n + 2)`, the polynomial-hash truncation error
`(m + 1) * (2 ^ k / p)` is bounded by `1 / (n + 1)`. -/
private theorem polyHash_err_le_inv_succ {k m n p : ℕ} (hp_gt : 2 ^ (k + m + n + 2) < p) :
    ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k / p) ≤ 1 / ((n : ℝ) + 1) := by
  have hpow_nat : 2 ^ k * (m + 1) * (n + 1) ≤ p := by
    have hm_lt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have hn_lt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have hprod : 2 ^ k * (m + 1) * (n + 1) ≤ 2 ^ k * 2 ^ (m + 1) * 2 ^ (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hm_lt.le) hn_lt.le
    have hexp : 2 ^ k * 2 ^ (m + 1) * 2 ^ (n + 1) ≤ 2 ^ (k + m + n + 2) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hprod.trans (hexp.trans hp_gt.le)
  have hpow_r : (2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ p := by
    exact_mod_cast hpow_nat
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr ((Nat.pos_of_ne_zero (by positivity)).trans hp_gt)
  rw [mul_div_assoc', div_le_div_iff₀ hp_pos (by positivity)]
  linarith

/-- Helper: asymptotic completeness bound for `gkDecider` from a simulator satisfying the
`BlackBoxZeroKnowledge` indistinguishability property against polynomial-time keyed verifiers. -/
private theorem gkDecider_eventually_completeness_ge {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (V : ThreeRoundVerifier enc) (prover : α → ThreeRoundProver)
    {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S)
    (hS_zk : ∀ (Vstar : α → List Bool → List Bool → List Bool),
      ComputableInPolyTime (fun p : (α × List Bool) × List Bool => Vstar p.1.1 p.1.2 p.2)
        (encProd (encProd enc encBits) encBits) encBits →
      (∀ x aux a, (Vstar x aux a).length = V.chalLen (enc x).length) →
      ∀ (pAux : ℕ → ℕ), PolynomiallyBounded pAux →
        ∀ (D : α → List Bool → ThreeRoundTranscript → ProbComp Bool),
          IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
            (fun p => D p.1.1 p.1.2 p.2) →
          ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
            ∀ (x : α) (aux : List Bool),
              x ∈ L → (enc x).length = n → aux.length ≤ pAux n →
              Game.advantage
                (ThreeRoundVerifier.realDistinguishGame (prover x) (D x aux) (Vstar x aux))
                (ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux)) ≤
                (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ^ k) :
    ∃ N₁ : ℕ, ∀ x : α, N₁ ≤ (enc x).length → x ∈ L →
      Pr[V.honestAccept x (prover x)] - 2 / (((enc x).length : ℝ) + 1) ≤
        Pr[gkDecider enc V S x] := by
  obtain ⟨cM, dM, hqbounds⟩ := (isOraclePPTOn_gkSimChecked V hS).query_bounds
  obtain ⟨fC, hfC_poly, hC⟩ := V.polyTime_chalLen.polyBounded_length
  let qLen : ℕ → ℕ := fun n => cM * (n + 1) ^ dM
  let m : ℕ → ℕ := fun n => qLen n + 1
  let M : ℕ → ℕ := fun n => (qLen n + 1) + (V.chalLen n + m n + n + 2)
  let pAux : ℕ → ℕ := fun n => (m n + 1) * (2 * (M n + 2) + 1)
  have hchal_poly : PolynomiallyBounded V.chalLen :=
    hfC_poly.mono_of_le fun n => by
      simpa only [encUnary_apply, List.length_replicate] using hC n
  have hq_poly : PolynomiallyBounded qLen := PolynomiallyBounded.of_forall_le cM dM fun _ => le_rfl
  have hm_poly : PolynomiallyBounded m := hq_poly.add (.const 1)
  have hM_poly : PolynomiallyBounded M :=
    (hq_poly.add (.const 1)).add (((hchal_poly.add hm_poly).add .id).add (.const 2))
  have hpAux_poly : PolynomiallyBounded pAux :=
    (hm_poly.add (.const 1)).mul (((PolynomiallyBounded.const 2).mul
      (hM_poly.add (.const 2))).add (.const 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk (gkPolyHashVerifier V) (computableInPolyTime_gkPolyHashVerifier V)
      (length_gkPolyHashVerifier V) pAux hpAux_poly (gkPolyHashDistinguisher V)
      (isPPTOn_gkPolyHashDistinguisher V) 1)
  refine ⟨N₁, fun x hxlen hxL => ?_⟩
  let n := (enc x).length
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := exists_prime_two_pow_lt_le (M n)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_L : 2 ^ (qLen n + 1) ≤ p :=
    (Nat.pow_le_pow_right (by norm_num) (by dsimp only [M]; omega)).trans hp_gt.le
  have hp_err : 2 ^ (V.chalLen n + m n + n + 2) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by dsimp only [M]; omega)) hp_gt
  have hQm : (gkSimChecked enc V S x).IsQueryBounded (m n) :=
    (hqbounds x).1.mono (Nat.le_succ _)
  obtain ⟨c₀, hgap⟩ := exists_polyHashKey_gkDecider_completeness_gap V (prover x) S x
    (p := p) (m := m n) (L := qLen n) (Nat.succ_pos _) hp_L hQm (hqbounds x).2
  have haux_le : (encodePolyHashKey c₀).length ≤ pAux n :=
    length_encodePolyHashKey_le hp_le c₀
  have hadv_r := NNReal.coe_le_coe.mpr (hN₁ n hxlen x (encodePolyHashKey c₀) hxL rfl haux_le)
  simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast] at hadv_r
  have herr_le := polyHash_err_le_inv_succ hp_err
  dsimp only at hgap
  change Pr[V.honestAccept x (prover x)] - 2 / ((n : ℝ) + 1) ≤ Pr[gkDecider enc V S x]
  have htwo : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  linarith

/-! ### Impossibility steps: Goldreich–Krawczyk (1996) -/

/-- Strict-PPT black-box zero-knowledge step toward [GoldreichKrawczyk1996] (general gap):
if a language `L` has a 3-round public-coin interactive proof with completeness `c`, black-box
zero knowledge (`BlackBoxZeroKnowledge`), and soundness `s` such that for every polynomial query
bound `q`, `q n * s n + 1 / 2 ^ chalLen n` eventually stays below some constant `t < c`, then
`L ∈ BPP enc`. -/
theorem mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (hzk : BlackBoxZeroKnowledge enc L π.verifier π.prover)
    (hgap : ∀ q : ℕ → ℕ, PolynomiallyBounded q →
      ∃ t : ℝ, t < c ∧
        ∀ᶠ n in Filter.atTop,
          (q n : ℝ) * s n + 1 / (2 : ℝ) ^ π.verifier.chalLen n ≤ t) :
    L ∈ BPP enc := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := hzk
  obtain ⟨cQ, dQ, hqbounds⟩ := hS_ppt.query_bounds
  let q : ℕ → ℕ := fun n => cQ * (n + 1) ^ dQ
  have hq_poly : PolynomiallyBounded q := by
    dsimp only [q]
    fun_prop
  obtain ⟨t, htc, ht_ev⟩ := hgap q hq_poly
  obtain ⟨N₁, hN₁⟩ := gkDecider_eventually_completeness_ge π.verifier π.prover hS_ppt hS_zk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ht_ev
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / (c - t))
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := (c + t) / 2) (s := t) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt) (by linarith)
    ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hn3 : N₃ ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    have hcomp := hN₁ x hn1 hxL
    have hε_le : 2 / (((enc x).length : ℝ) + 1) ≤ (c - t) / 2 := by
      have hden : 4 / (c - t) < ((enc x).length : ℝ) + 1 := by
        have : (N₃ : ℝ) ≤ (enc x).length := by exact_mod_cast hn3
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_iff₀ (sub_pos.mpr htc)] at hden
      linarith
    linarith [π.complete x hxL]
  · intro x hxlen hxL
    have hn2 : N₂ ≤ (enc x).length := ((le_max_left _ _).trans (le_max_right _ _)).trans hxlen
    exact (gkDecider_soundness_le_add_inv_card π S hxL (hqbounds x).1).trans
      (hN₂ (enc x).length hn2)

/-- Strict-PPT black-box zero-knowledge step toward [GoldreichKrawczyk1996]:
any language `L` admitting a 3-round public-coin interactive proof with positive completeness
`c > 0`, negligible soundness (`π.NegligibleSoundness`), and black-box computational zero
knowledge (`BlackBoxZeroKnowledge`) belongs to `BPP enc`. -/
theorem mem_BPP_of_blackBoxZeroKnowledge {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (hc : 0 < c) (hs : π.NegligibleSoundness)
    (hzk : BlackBoxZeroKnowledge enc L π.verifier π.prover) :
    L ∈ BPP enc := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := hzk
  obtain ⟨cQ, dQ, hqbounds⟩ := hS_ppt.query_bounds
  obtain ⟨ε_s, hε_s_neg, hε_s_le⟩ := hs
  let q1 : ℕ → ℕ := fun n => cQ * (n + 1) ^ dQ + 1
  have hq1_poly : PolynomiallyBounded q1 := by
    dsimp only [q1]
    fun_prop
  have hprod_neg : Negligible (fun n => (q1 n : ℝ≥0) * ε_s n) :=
    hε_s_neg.polynomiallyBounded_mul hq1_poly
  obtain ⟨M, hM⟩ := exists_nat_gt (6 / c)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM
    linarith [div_pos (by norm_num : (0 : ℝ) < 6) hc]
  have hprod_ev := hprod_neg.eventually_le_inv_polynomial (p := fun _ => M)
    (PolynomiallyBounded.const M) (fun _ => hMpos)
  obtain ⟨N₁, hN₁⟩ := gkDecider_eventually_completeness_ge π.verifier π.prover hS_ppt hS_zk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hprod_ev
  let N₀ : ℕ := max N₁ (max N₂ M)
  have h2invM : (2 : ℝ) / M ≤ c / 3 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 3)]
    rw [div_lt_iff₀ hc] at hM
    linarith
  have hinvM : (1 : ℝ) / M ≤ c / 3 := by
    have : (1 : ℝ) / M ≤ 2 / M := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg M)
    linarith
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := 2 * c / 3) (s := c / 3) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt)
    (by linarith) ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hnM : M ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    have hcomp := hN₁ x hn1 hxL
    have hle_M : (M : ℝ) ≤ ((enc x).length : ℝ) + 1 := by
      have : (M : ℝ) ≤ (enc x).length := by exact_mod_cast hnM
      linarith
    have hε_le : 2 / (((enc x).length : ℝ) + 1) ≤ c / 3 := by
      have hstep : 2 / (((enc x).length : ℝ) + 1) ≤ 2 / (M : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hMpos) hle_M
      linarith
    linarith [π.complete x hxL]
  · intro x hxlen hxL
    have hn2 : N₂ ≤ (enc x).length := ((le_max_left _ _).trans (le_max_right _ _)).trans hxlen
    have hsound := gkDecider_soundness_le_succ_mul π S hxL (hqbounds x).1
    have hbound : (((cQ * ((enc x).length + 1) ^ dQ + 1 : ℕ) : ℝ) * s (enc x).length) ≤
        ((q1 (enc x).length : ℝ≥0) * ε_s (enc x).length : ℝ≥0) := by
      dsimp only [q1]
      push_cast
      exact mul_le_mul_of_nonneg_left (hε_s_le (enc x).length) (by positivity)
    exact hsound.trans (hbound.trans ((hN₂ (enc x).length hn2).trans hinvM))

/-- Contrapositive step of `mem_BPP_of_blackBoxZeroKnowledge`: no language outside `BPP enc` has a
3-round public-coin black-box zero-knowledge proof with positive completeness and negligible
soundness. -/
theorem not_exists_threeRound_blackBoxZeroKnowledge_of_not_mem_BPP {α : Type}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∉ BPP enc) {c : ℝ} (hc : 0 < c) :
    ¬ ∃ (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
        π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover :=
  fun ⟨_, π, hs, hzk⟩ => hL (mem_BPP_of_blackBoxZeroKnowledge π hc hs hzk)

/-- Strict-PPT black-box zero-knowledge `NP ⊆ BPP` step toward [GoldreichKrawczyk1996]: if every
language in `NP enc` admits a 3-round public-coin black-box zero-knowledge interactive proof with
positive completeness and negligible soundness, then `NP enc ⊆ BPP enc`. -/
theorem NP_subset_BPP_of_forall_threeRound_blackBoxZeroKnowledge {α : Type}
    {enc : α ↪ List Bool}
    (h : ∀ L ∈ NP enc, ∃ (c : ℝ) (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
      0 < c ∧ π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover) :
    NP enc ⊆ BPP enc := by
  intro L hL
  obtain ⟨c, s, π, hc, hs, hzk⟩ := h L hL
  exact mem_BPP_of_blackBoxZeroKnowledge π hc hs hzk

/-! ### Non-vacuity and negative/boundary witnesses -/

/-- Trivial 3-round public-coin verifier for `{ w : List Bool | w.headD false = true }`: uses
challenge length `n` and accepts iff `x.headD false = true`. -/
@[expose] def trivialThreeRoundVerifier : ThreeRoundVerifier encBits where
  chalLen n := n
  verify x _ := x.headD false
  polyTime_chalLen := ComputableInPolyTime.id'
  polyTime_verify := by
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
      polytime
    exact hhead.comp (ComputableInPolyTime.fst _ _)

/-- Trivial honest 3-round prover sending empty commitment and empty response. -/
@[expose] noncomputable def trivialThreeRoundProver : ThreeRoundProver where
  State := Unit
  firstMsg := PMF.pure ([], ())
  secondMsg _ _ := PMF.pure []

/-- Non-vacuity witness: a valid 3-round public-coin proof for `{ w | w.headD false = true }`
(which has both members and non-members) with completeness `1` and soundness `0`. -/
@[expose] noncomputable def trivialThreeRoundProof :
    ThreeRoundProof encBits { w : List Bool | w.headD false = true } 1 (fun _ => 0) where
  verifier := trivialThreeRoundVerifier
  prover _ := trivialThreeRoundProver
  complete x hx := by
    have h : x.headD false = true := hx
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      trivialThreeRoundVerifier, trivialThreeRoundProver, PMF.map_bind, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, h]
    simp [PMF.bind_const]
  sound x hx P := by
    have h : x.headD false = false := Bool.eq_false_iff.mpr hx
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      trivialThreeRoundVerifier, PMF.map_bind, PMF.map_comp, Function.comp_def, h]
    simp

/-- `trivialThreeRoundProof` has negligible soundness (`ε = 0`). -/
theorem negligibleSoundness_trivialThreeRoundProof :
    trivialThreeRoundProof.NegligibleSoundness :=
  ⟨fun _ => 0, negligible_zero, fun _ => le_rfl⟩

/-- Non-vacuity witness: `trivialThreeRoundProof` satisfies `BlackBoxZeroKnowledge` with exact
simulation (zero distinguishing advantage) via a 1-query PPT black-box simulator. -/
theorem blackBoxZeroKnowledge_trivial :
    BlackBoxZeroKnowledge encBits { w : List Bool | w.headD false = true }
      trivialThreeRoundProof.verifier trivialThreeRoundProof.prover := by
  let S : List Bool → FunctionOracleComp Unit ThreeRoundTranscript := fun x => do
    let c ← List.take x.length <$> ProbOracleComp.query ((), [])
    pure ⟨[], c, []⟩
  have hS_ppt : IsOraclePPTOn encBits encThreeRoundTranscript S := by
    have hq : IsOraclePPTOn encBits encBits
        (fun x => List.take x.length <$> ProbOracleComp.query ((), [])) :=
      IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
        (ComputableInPolyTime.encoding_length encBits)
    have hmk : ComputableInPolyTime (fun c : List Bool => ThreeRoundTranscript.mk [] c [])
        encBits encThreeRoundTranscript :=
      encThreeRoundTranscript_mk_polyTime (ComputableInPolyTime.const [])
        ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    exact hq.map hmk
  refine ⟨S, hS_ppt, fun Vstar _ hVlen _ _ D _ _ =>
    Filter.Eventually.of_forall fun n x aux _ _ _ => ?_⟩
  have heq :
      ThreeRoundVerifier.realDistinguishGame (trivialThreeRoundProof.prover x) (D x aux)
          (Vstar x aux) =
        ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux) := by
    have htake : (Vstar x aux []).take x.length = Vstar x aux [] :=
      List.take_of_length_le (hVlen x aux []).le
    simp only [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
      ThreeRoundVerifier.simDistinguishGame, trivialThreeRoundProof, trivialThreeRoundProver, S,
      evalWithChallengeOracle_bind, evalWithChallengeOracle_map, evalWithChallengeOracle_query,
      evalWithChallengeOracle_pure, PMF.pure_bind, PMF.pure_map, htake]
  rw [heq, Game.advantage_self]
  exact zero_le

/-- Broken 3-round verifier that always accepts regardless of instance or transcript. -/
@[expose] def alwaysAcceptThreeRoundVerifier (k : ℕ) : ThreeRoundVerifier encBits where
  chalLen _ := k
  verify _ _ := true
  polyTime_chalLen := ComputableInPolyTime.const k
  polyTime_verify := ComputableInPolyTime.const true

/-- Boundary witness (unqueried-challenge tightness): when `S_noQuery` never queries the oracle
and outputs a fixed `k`-bit challenge against `alwaysAcceptThreeRoundVerifier k`, `gkDecider`
accepts with probability *exactly* `1 / 2 ^ k`, witnessing tightness of the `+ 1 / |Challenge|`
term in `gkDecider_soundness_le_add_inv_card`. -/
theorem prob_gkDecider_unqueried_eq_inv_card (k : ℕ) (x : List Bool) :
    let S_noQuery : List Bool → FunctionOracleComp Unit ThreeRoundTranscript :=
      fun _ => pure ⟨[], List.replicate k false, []⟩
    Pr[gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x] =
      1 / (2 : ℝ) ^ k := by
  intro S_noQuery
  have heval : ProbComp.eval (gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x) =
      (BitString.uniformList k).map fun c => decide (List.replicate k false = c.take k) := by
    rw [eval_gkDecider_eq_bind]
    simp only [S_noQuery, alwaysAcceptThreeRoundVerifier, ProbOracleComp.runWith_pure,
      PMF.pure_bind, List.lookup_nil, Bool.true_and]
    rfl
  have hmap :
      ((BitString.uniformList k).map fun c =>
          decide (List.replicate k false = c.take k)) true =
        ((2 : ENNReal) ^ k)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (List.replicate k false)]
    · simp [BitString.uniformList_apply]
    · intro c hc
      by_cases hlen : c.length = k
      · have hne : List.replicate k false ≠ c.take k := by
          rw [List.take_of_length_le hlen.le]
          exact Ne.symm hc
        simp [hne]
      · simp [BitString.uniformList_apply, hlen]
  change ((ProbComp.eval (gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x))
      true).toReal = 1 / (2 : ℝ) ^ k
  rw [heval, hmap]
  simp [one_div]

/-- Negative witness: `alwaysAcceptThreeRoundVerifier k` accepts `[false]` (which is outside
`{ w | w.headD false = true }`) with probability `1`, falsifying soundness `≤ s` for every
`s < 1`. -/
theorem not_threeRoundSound_alwaysAccept (k : ℕ) {s : ℝ} (hs : s < 1) :
    ¬ ∀ x ∉ ({ w : List Bool | w.headD false = true }), ∀ P : ThreeRoundProver,
      Pr[(alwaysAcceptThreeRoundVerifier k).honestAccept x P] ≤ s := by
  intro h
  have h1 := h [false] (by simp) trivialThreeRoundProver
  have hacc :
      Pr[(alwaysAcceptThreeRoundVerifier k).honestAccept [false] trivialThreeRoundProver] = 1 := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      alwaysAcceptThreeRoundVerifier, trivialThreeRoundProver, PMF.map_bind, PMF.pure_bind,
      PMF.map_comp, Function.comp_def]
    simp [PMF.bind_const]
  rw [hacc] at h1
  linarith

/-- Unconditional falsification of `BlackBoxZeroKnowledge`: for any language `L ∉ BPP encBits`,
a 3-round prover on `Set.univ` whose response encodes membership in `L` is not black-box zero
knowledge (otherwise the simulator would place `L ∈ BPP encBits`). -/
theorem not_blackBoxZeroKnowledge_nonBPP :
    ∃ prover : List Bool → ThreeRoundProver,
      ¬ BlackBoxZeroKnowledge encBits Set.univ (alwaysAcceptThreeRoundVerifier 0) prover := by
  classical
  obtain ⟨L, hL⟩ := exists_not_mem_BPP
  let prover : List Bool → ThreeRoundProver := fun x =>
    { State := Unit
      firstMsg := PMF.pure ([], ())
      secondMsg := fun _ _ => PMF.pure [decide (x ∈ L)] }
  refine ⟨prover, fun ⟨S, hS_ppt, hS_zk⟩ => hL ?_⟩
  let V0 : List Bool → List Bool → List Bool → List Bool := fun _ _ _ => []
  let D_dist : List Bool → List Bool → ThreeRoundTranscript → ProbComp Bool :=
    fun _ _ tr => pure (tr.response.headD false)
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
    polytime
  have hD_ppt : IsPPTOn (encProd (encProd encBits encBits) encThreeRoundTranscript) encBool
      (fun p => D_dist p.1.1 p.1.2 p.2) :=
    (hhead.comp (encThreeRoundTranscript_response_polyTime (ComputableInPolyTime.snd _ _))).isPPTOn
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk V0 (ComputableInPolyTime.const []) (fun _ _ _ => rfl) (fun _ => 0)
      (PolynomiallyBounded.const 0) D_dist hD_ppt 1)
  let decider : List Bool → ProbComp Bool := fun x =>
    (fun tr => tr.response.headD false) <$> (S x).run fun _ => pure []
  have hdec_ppt : IsPPTOn encBits encBool decider :=
    hS_ppt.isPPTOn_runEmptyOracle.map
      (hhead.comp (encThreeRoundTranscript_response_polyTime ComputableInPolyTime.id'))
  have hclose : ∀ x : List Bool, max N₁ 3 ≤ x.length →
      |(if x ∈ L then (1 : ℝ) else 0) - Pr[decider x]| ≤ 1 / 3 := fun x hx => by
    have hadv := hN₁ x.length ((le_max_left N₁ 3).trans hx) x [] trivial rfl (by simp)
    have hreal : Pr[ThreeRoundVerifier.realDistinguishGame (prover x) (D_dist x []) (V0 x [])] =
        if x ∈ L then 1 else 0 := by
      by_cases hxL : x ∈ L <;>
        simp [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
          prover, D_dist, hxL]
    have hsim : Pr[ThreeRoundVerifier.simDistinguishGame (S x) (D_dist x []) (V0 x [])] =
        Pr[decider x] := by
      simp only [ThreeRoundVerifier.simDistinguishGame, evalWithChallengeOracle, D_dist, V0,
        decider, ProbComp.eval_map, ProbComp.eval_pure]
      rfl
    have h1 := NNReal.coe_le_coe.mpr hadv
    simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast,
      Game.coe_advantage, Game.coe_succProbability, hreal, hsim] at h1
    have hge3 : (3 : ℝ) ≤ x.length := by exact_mod_cast (le_max_right N₁ 3).trans hx
    have hinv : 1 / ((x.length : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact h1.trans hinv
  refine mem_BPP_of_isPPTOn_eventually_gap (D := decider) (c := 2 / 3) (s := 1 / 3)
    (N₀ := max N₁ 3) hdec_ppt (by norm_num) ?_ ?_
  · intro x hx hxL
    have habs := hclose x hx
    rw [ite_eq_left hxL] at habs
    linarith [(le_abs_self _).trans habs]
  · intro x hx hxL
    have habs := hclose x hx
    rw [ite_eq_right hxL] at habs
    linarith [(neg_le_abs _).trans habs]

end Cslib.Crypto.Impossibilities
