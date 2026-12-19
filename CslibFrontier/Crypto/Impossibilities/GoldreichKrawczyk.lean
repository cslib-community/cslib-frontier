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
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Impossibilities.GoldreichOren
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Goldreich–Krawczyk Impossibility of 3-Round Black-Box Zero Knowledge

This module formalizes the Goldreich–Krawczyk impossibility theorem [GoldreichKrawczyk1996]:
any language `L` admitting a 3-round public-coin (prover-first: `P₁ → commit`, `V → challenge`,
`P₂ → response`, `V_dec(x, commit, challenge, response)`) interactive proof system with positive
completeness `c > 0`, negligible soundness (or sufficiently small `q · s + 1 / |Challenge|`), and
black-box PPT zero knowledge (`BlackBoxZeroKnowledge`) belongs to `BPP`. Consequently, no language
outside `BPP` has such a 3-round black-box zero-knowledge proof, and `NP` admits 3-round black-box
zero-knowledge proofs with negligible soundness only if `NP ⊆ BPP`.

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
3. **Completeness via lazy-vs-eager random oracle (`gkDecider_completeness_ge`)**: For any `x ∈ L`
   and any `δ > 0`, choose a finite domain `dom` covering all queries of `gkSimChecked` and all
   but `δ` mass of `P.firstMsg`. By `RandomOracle.interpret_prob_eq_memoize_map`, averaging the
   simulated game over a uniform table `table : dom → (Fin (chalLen n) → Bool)` equals
   `ProbComp.eval (gkDecider x)` exactly, while averaging the real game equals `V.honestAccept x P`
   up to `δ`. Applying black-box zero knowledge to `verifyOracleDistinguisher` and letting `δ → 0`
   gives `Pr[V.honestAccept x P] - ε ≤ Pr[gkDecider x]`.
4. Combining completeness and soundness through `mem_BPP_of_isPPTOn_eventually_gap` yields
   `L ∈ BPP enc` (`goldreichKrawczyk_mem_BPP`, `goldreichKrawczyk_mem_BPP_of_eventually_gap`).

## Main definitions

* `Cslib.Crypto.Impossibilities.ThreeRoundTranscript`, `encThreeRoundTranscript`: 3-round
  protocol transcript `(commit, challenge, response)` with its structure encoding.
* `Cslib.Crypto.Impossibilities.ThreeRoundVerifier`, `ThreeRoundProver`, `ThreeRoundProof`:
  3-round public-coin interactive proof system with completeness `c` and soundness `s`.
* `Cslib.Crypto.Impossibilities.BlackBoxZeroKnowledge`: black-box computational zero knowledge
  with a single uniform strict oracle PPT simulator against all deterministic challenge verifiers
  and uniform strict oracle PPT distinguishers.
* `Cslib.Crypto.Impossibilities.gkSimChecked`, `gkDecider`, `gkCheatingProverAt`,
  `gkRandomIndexCheatingProver`, `gkUnqueriedProver`: the Goldreich–Krawczyk decider and
  cheating provers.

## Main results

* `Cslib.Crypto.Impossibilities.isPPTOn_gkDecider`: uniform strict PPT witness for `gkDecider`.
* `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_randomIndex`,
  `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_add_inv_card`,
  `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_succ_mul`: concrete quantitative soundness
  bounds.
* `Cslib.Crypto.Impossibilities.gkDecider_completeness_ge`: concrete quantitative completeness
  bound.
* `Cslib.Crypto.Impossibilities.goldreichKrawczyk_mem_BPP`,
  `Cslib.Crypto.Impossibilities.goldreichKrawczyk_mem_BPP_of_eventually_gap`,
  `Cslib.Crypto.Impossibilities.not_exists_threeRoundBBZK_of_not_mem_BPP`,
  `Cslib.Crypto.Impossibilities.NP_subset_BPP_of_forall_threeRoundBBZK`: the Goldreich–Krawczyk
  impossibility theorems and `NP ⊆ BPP` corollary.
* Non-vacuity and boundary/negative witnesses: `trivialThreeRoundProof`,
  `blackBoxZeroKnowledge_trivial`, `prob_gkDecider_unqueried_eq_inv_card`,
  `not_threeRoundSound_alwaysAccept`, `not_blackBoxZeroKnowledge_nonBPP`.

## References

* [O. Goldreich, H. Krawczyk,
  *On the Composition of Zero-Knowledge Proof Systems*][GoldreichKrawczyk1996]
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

/-- Run a single-channel `FunctionOracleComp Unit β` against a deterministic challenge oracle
`f : List Bool → List Bool`, with fresh uniform private coins. -/
@[expose] noncomputable def evalWithChallengeOracle {β : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) : PMF β :=
  ProbComp.eval (prog.run fun q => pure (f q.2))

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

/-- Real distinguishing game for prover `P`, oracle distinguisher `D`, and deterministic challenge
oracle `f`: generate a real transcript with `f`, then run `D` with oracle access to `f`. -/
@[expose] noncomputable def realDistinguishGame (P : ThreeRoundProver)
    (D : ThreeRoundTranscript → FunctionOracleComp Unit Bool)
    (f : List Bool → List Bool) : Game :=
  (realTranscriptWith P f).bind fun tr => evalWithChallengeOracle f (D tr)

/-- Simulated distinguishing game for black-box simulator `S`, oracle distinguisher `D`, and
deterministic challenge oracle `f`: run `S` with oracle `f`, then run `D` on the resulting
transcript with the same oracle `f`. -/
@[expose] noncomputable def simDistinguishGame
    (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (D : ThreeRoundTranscript → FunctionOracleComp Unit Bool)
    (f : List Bool → List Bool) : Game :=
  evalWithChallengeOracle f (S >>= D)

/-- Canonical verifier-consistency oracle distinguisher: given `(x, tr)`, queries the challenge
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

/-- Against any valid challenge function `f` (`∀ a, (f a).length = V.chalLen |(enc x)|`),
`verifyOracleDistinguisher` on `realTranscriptWith P f` accepts iff `V.verify x` accepts. -/
theorem realDistinguishGame_verifyOracleDistinguisher (V : ThreeRoundVerifier enc)
    (P : ThreeRoundProver) (x : α) (f : List Bool → List Bool)
    (hf : ∀ a, (f a).length = V.chalLen (enc x).length) :
    realDistinguishGame P (V.verifyOracleDistinguisher x) f =
      (realTranscriptWith P f).map (V.verify x) := by
  simp only [realDistinguishGame, realTranscriptWith, verifyOracleDistinguisher,
    evalWithChallengeOracle_bind, evalWithChallengeOracle_map, evalWithChallengeOracle_query,
    evalWithChallengeOracle_pure, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    PMF.pure_map, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  simp [List.take_of_length_le (hf p.1).le]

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

/-- Negligible soundness for a 3-round proof system: `s n` is dominated by a `Negligible`
nonnegative sequence. -/
def ThreeRoundProof.NegligibleSoundness {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (_π : ThreeRoundProof enc L c s) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, s n ≤ (ε n : ℝ)

/-! ### Black-box computational zero knowledge -/

/-- **Black-box computational zero knowledge** for a 3-round public-coin proof system `(V, prover)`
on `L`: there exists a single uniform strict oracle PPT black-box simulator
`S : α → FunctionOracleComp Unit ThreeRoundTranscript` such that for every uniform strict oracle
PPT distinguisher `D` (with oracle access to the verifier's challenge function) and every exponent
`k : ℕ`, eventually in `n = |(enc x)|`, every `x ∈ L` of length `n` and every deterministic
challenge function `f : List Bool → List Bool` outputting `V.chalLen n`-bit challenges have
distinguishing advantage at most `1 / (n + 1) ^ k`. -/
def BlackBoxZeroKnowledge {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (V : ThreeRoundVerifier enc) (prover : α → ThreeRoundProver) : Prop :=
  ∃ S : α → FunctionOracleComp Unit ThreeRoundTranscript,
    IsOraclePPTOn enc encThreeRoundTranscript S ∧
    ∀ D : α → ThreeRoundTranscript → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encProd enc encThreeRoundTranscript) encBool (fun p => D p.1 p.2) →
      ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
        ∀ (x : α) (f : List Bool → List Bool),
          x ∈ L → (enc x).length = n →
          (∀ a, (f a).length = V.chalLen n) →
          Game.advantage
            (ThreeRoundVerifier.realDistinguishGame (prover x) (D x) f)
            (ThreeRoundVerifier.simDistinguishGame (S x) (D x) f) ≤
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

/-- Lazy memoized challenge-oracle handler drawing fresh challenges from `chalDist`. -/
@[expose] noncomputable def lazyChallengeHandler (chalDist : PMF (List Bool)) :
    Unit × List Bool → List (List Bool × List Bool) →
      PMF (List Bool × List (List Bool × List Bool)) :=
  fun q cache => Cslib.memoize (fun _ => chalDist) q.2 cache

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

/-! ### Lazy-vs-eager random-oracle completeness bound -/

/-- Restrict a `FunctionOracleComp Unit β` whose queries all lie in a finite domain `dom` to a
`ProbOracleComp` over the finite query type `dom`. -/
private def restrictProbQueries {β : Type} (dom : Finset (List Bool)) :
    (prog : FunctionOracleComp Unit β) →
    prog.QueriesSatisfy (fun q => q.2 ∈ dom) →
    ProbOracleComp (fun _ : dom => List Bool) β
  | .pure a, _ => .pure a
  | .liftBind (.inl n) cont, hdom =>
      let h := OracleComp.QueriesSatisfy.liftBind_iff.mp hdom
      .liftBind (.inl n) fun r => restrictProbQueries dom (cont r) (h.2 r)
  | .liftBind (.inr ((), a)) cont, hdom =>
      let h := OracleComp.QueriesSatisfy.liftBind_iff.mp hdom
      .liftBind (.inr ⟨a, h.1⟩) fun c => restrictProbQueries dom (cont c) (h.2 c)

/-- List memoization commutes with `restrictProbQueries`. -/
private theorem run_memoize_restrictProbQueries {β : Type} (dom : Finset (List Bool))
    (chalDist : PMF (List Bool)) (prog : FunctionOracleComp Unit β)
    (hdom : prog.QueriesSatisfy (fun q => q.2 ∈ dom)) (cache : List (List Bool × List Bool)) :
    (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (fun k : dom => Cslib.memoize (fun _ => chalDist) k.val))
        (restrictProbQueries dom prog hdom)).run cache =
      ProbOracleComp.runWith (lazyChallengeHandler chalDist) prog cache := by
  let handler := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (fun k : dom => Cslib.memoize (fun _ => chalDist) k.val)
  change (OracleComp.interpret handler (restrictProbQueries dom prog hdom)).run cache = _
  induction prog generalizing cache with
  | pure a => rfl
  | liftBind q cont ih =>
    have h := OracleComp.QueriesSatisfy.liftBind_iff.mp hdom
    cases q with
    | inl n =>
      have hlhs :
          (OracleComp.interpret handler
            (restrictProbQueries dom (PFunctor.FreeM.liftBind (Sum.inl n) cont) hdom)).run cache =
          (ProbComp.unifOracle n).bind fun r =>
            (OracleComp.interpret handler
              (restrictProbQueries dom (cont r) (h.2 r))).run cache := by
        change (OracleComp.interpret handler
            (ProbOracleComp.sample (ProbComp.unifFin n) >>=
              fun r => restrictProbQueries dom (cont r) (h.2 r))).run cache = _
        simp only [handler, OracleComp.interpret_bind, ProbOracleComp.sample_unifFin,
          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      have hrhs :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inl n) cont) cache =
            (ProbComp.unifOracle n).bind fun r =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont r) cache := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          ProbComp.eval_unifFin]
        rfl
      rw [hlhs, hrhs]
      exact congrArg (PMF.bind _) (funext fun r => ih r (h.2 r) cache)
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have hlhs :
          (OracleComp.interpret handler
            (restrictProbQueries dom (PFunctor.FreeM.liftBind (Sum.inr ((), a)) cont) hdom)).run
              cache =
          (Cslib.memoize (fun _ => chalDist) a cache).bind fun p =>
            (OracleComp.interpret handler
              (restrictProbQueries dom (cont p.1) (h.2 p.1))).run p.2 := by
        change (OracleComp.interpret handler
            (ProbOracleComp.query (spec := fun _ : dom => List Bool) ⟨a, h.1⟩ >>=
              fun c => restrictProbQueries dom (cont c) (h.2 c))).run cache = _
        simp only [handler, ProbOracleComp.query, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
          PMF.monad_bind_eq_bind]
        rfl
      have hrhs :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inr ((), a)) cont) cache =
            (Cslib.memoize (fun _ => chalDist) a cache).bind fun p =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont p.1) p.2 := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.query ((), a) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rfl
      rw [hlhs, hrhs]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 (h.2 p.1) p.2)

/-- Evaluating against a completed table `f_table` agrees with interpreting `restrictProbQueries`
against `table`. -/
private theorem evalWithChallengeOracle_restrictProbQueries {β : Type} (dom : Finset (List Bool))
    (k : ℕ) (table : dom → Fin k → Bool) (prog : FunctionOracleComp Unit β)
    (hdom : prog.QueriesSatisfy (fun q => q.2 ∈ dom)) :
    let f_table : List Bool → List Bool := fun a =>
      if h : a ∈ dom then List.ofFn (table ⟨a, h⟩) else List.replicate k false
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q : dom => PMF.pure (List.ofFn (table q))))
        (restrictProbQueries dom prog hdom) =
      evalWithChallengeOracle f_table prog := by
  intro f_table
  rw [evalWithChallengeOracle, ← ProbOracleComp.interpret_pure_eq_eval_run]
  induction prog with
  | pure a => rfl
  | liftBind q cont ih =>
    have h := OracleComp.QueriesSatisfy.liftBind_iff.mp hdom
    cases q with
    | inl n =>
      change (ProbComp.unifOracle n).bind (fun r =>
          OracleComp.interpret _ (restrictProbQueries dom (cont r) (h.2 r))) =
        (ProbComp.unifOracle n).bind (fun r => OracleComp.interpret _ (cont r))
      exact congrArg (PMF.bind _) (funext fun r => ih r (h.2 r))
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have ha : a ∈ dom := h.1
      have hfa : f_table a = List.ofFn (table ⟨a, ha⟩) := by simp [f_table, ha]
      change (PMF.pure (List.ofFn (table ⟨a, ha⟩))).bind (fun c =>
          OracleComp.interpret _ (restrictProbQueries dom (cont c) (h.2 c))) =
        (PMF.pure (f_table a)).bind (fun c => OracleComp.interpret _ (cont c))
      rw [hfa, PMF.pure_bind, PMF.pure_bind]
      exact ih (List.ofFn (table ⟨a, ha⟩)) (h.2 _)

/-- Lazy-to-eager equivalence for `gkDecider`: averaging `simDistinguishGame` over a uniform
challenge table on any finite domain `dom` covering all queries of `gkSimChecked` equals
`ProbComp.eval (gkDecider enc V S x)` identically. -/
private theorem eval_gkDecider_eq_uniform_table {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) (dom : Finset (List Bool))
    (hdom : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2 ∈ dom)) :
    let k := V.chalLen (enc x).length
    let fOf (table : dom → Fin k → Bool) : List Bool → List Bool := fun a =>
      if h : a ∈ dom then List.ofFn (table ⟨a, h⟩) else List.replicate k false
    ProbComp.eval (gkDecider enc V S x) =
      (PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
        ThreeRoundVerifier.simDistinguishGame (S x)
          (V.verifyOracleDistinguisher x) (fOf table) := by
  intro k fOf
  have hsample : ∀ _ : dom,
      BitString.uniformList k = (PMF.uniformOfFintype (Fin k → Bool)).map List.ofFn :=
    fun _ => rfl
  have hlazy := RandomOracle.interpret_prob_eq_memoize_map
    (Query := dom) (Value := Fin k → Bool) (Key' := List Bool) (Value' := List Bool)
    (Function.Embedding.subtype (· ∈ dom)) List.ofFn
    (fun _ => PMF.uniformOfFintype (Fin k → Bool))
    (fun _ => BitString.uniformList k) hsample
    (restrictProbQueries dom (gkSimChecked enc V S x) hdom)
  rw [Probability.PMF.pi_uniformOfFintype] at hlazy
  simp only [Function.Embedding.coe_subtype] at hlazy
  rw [run_memoize_restrictProbQueries dom (BitString.uniformList k) _ hdom []] at hlazy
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
  rw [hdec, ← hlazy]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  exact evalWithChallengeOracle_restrictProbQueries dom k table (gkSimChecked enc V S x) hdom

/-- Evaluating a uniform random function `table : dom → Fin k → Bool` at a fixed point `q : dom`
yields `BitString.uniformList k`. -/
private theorem uniform_table_eval_apply (dom : Finset (List Bool)) (k : ℕ) (q : dom) :
    (PMF.uniformOfFintype (dom → Fin k → Bool)).map (fun table => List.ofFn (table q)) =
      BitString.uniformList k := by
  have hlazy := RandomOracle.interpret_prob_eq_memoize_map
    (Query := dom) (Value := Fin k → Bool) (Key' := List Bool) (Value' := List Bool)
    (Function.Embedding.subtype (· ∈ dom)) List.ofFn
    (fun _ => PMF.uniformOfFintype (Fin k → Bool))
    (fun _ => BitString.uniformList k) (fun _ => rfl)
    (ProbOracleComp.query (spec := fun _ : dom => List Bool) q)
  rw [Probability.PMF.pi_uniformOfFintype] at hlazy
  simp only [Function.Embedding.coe_subtype, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run, PMF.monad_bind_eq_bind, Cslib.memoize, List.lookup_nil,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_pure] at hlazy
  simpa only [PMF.map, Function.comp_def] using hlazy

/-- Any discrete distribution `μ : PMF γ` places all but at most `δ` probability mass on some
finite subset `F : Finset γ`. -/
private theorem exists_finset_prob_compl_le {γ : Type} [DecidableEq γ] (μ : PMF γ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset γ, Pr[μ.map fun a => decide (a ∉ F)] ≤ δ := by
  have hlt : 1 - ENNReal.ofReal δ < ∑' a, μ a := by
    rw [μ.tsum_coe]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [tsum_eq_iSup_sum] at hlt
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hlt
  refine ⟨F, ?_⟩
  have hsum : ∑ a ∈ F, μ a + (μ.map fun a => decide (a ∉ F)) true = 1 := by
    rw [← μ.tsum_coe, PMF.map_apply]
    have hsplit : ∑' a, μ a =
        (∑' a, if a ∈ F then μ a else 0) + (∑' a, if a ∉ F then μ a else 0) := by
      rw [← tsum_add]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ F <;> simp [ha]
    have hfinSum : (∑' a, if a ∈ F then μ a else 0) = ∑ a ∈ F, μ a := by
      rw [tsum_eq_sum (s := F) fun a ha => ite_eq_right ha]
      exact Finset.sum_congr rfl fun a ha => ite_eq_left ha
    rw [hsplit, hfinSum]
    congr 1
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ F <;> simp [ha]
  have hcompl_le : (μ.map fun a => decide (a ∉ F)) true ≤ ENNReal.ofReal δ := by
    have h1 : 1 - ENNReal.ofReal δ ≤ ∑ a ∈ F, μ a := hF.le
    have hsub : (μ.map fun a => decide (a ∉ F)) true = 1 - ∑ a ∈ F, μ a :=
      ENNReal.eq_sub_of_add_eq (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
        ((add_comm _ _).trans hsum)
    rw [hsub]
    refine tsub_le_iff_left.mpr ?_
    exact tsub_le_iff_right.mp h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le).trans
    (by rw [ENNReal.toReal_ofReal hδ.le])

/-- Averaging `realDistinguishGame` over a uniform challenge table on `dom` agrees with
`V.honestAccept x P` up to the probability that `P.firstMsg` falls outside `dom`. -/
private theorem prob_honestAccept_sub_le_uniform_table {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver) (x : α) (dom : Finset (List Bool)) :
    let k := V.chalLen (enc x).length
    let fOf (table : dom → Fin k → Bool) : List Bool → List Bool := fun a =>
      if h : a ∈ dom then List.ofFn (table ⟨a, h⟩) else List.replicate k false
    Pr[V.honestAccept x P] - Pr[(P.firstMsg.map Prod.fst).map fun a => decide (a ∉ dom)] ≤
      Pr[(PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
        ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table)] := by
  intro k fOf
  have hvalid : ∀ table a, (fOf table a).length = k := fun table a => by
    dsimp only [fOf]
    split_ifs <;> simp
  have hreal_avg :
      ((PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
        ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table)) =
      P.firstMsg.bind fun p =>
        (PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
          (P.secondMsg p.2 (fOf table p.1)).map fun z => V.verify x ⟨p.1, fOf table p.1, z⟩ := by
    have hstep : ∀ table,
        ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table) =
          P.firstMsg.bind fun p =>
            (P.secondMsg p.2 (fOf table p.1)).map fun z => V.verify x ⟨p.1, fOf table p.1, z⟩ :=
      fun table => by
        rw [V.realDistinguishGame_verifyOracleDistinguisher P x (fOf table) (hvalid table)]
        simp [ThreeRoundVerifier.realTranscriptWith, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [hstep]
    rw [PMF.bind_comm]
  have hle_enn :
      (V.honestAccept x P) true ≤
        ((PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
          ThreeRoundVerifier.realDistinguishGame P
            (V.verifyOracleDistinguisher x) (fOf table)) true +
        ((P.firstMsg.map Prod.fst).map fun a => decide (a ∉ dom)) true := by
    rw [hreal_avg, ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      PMF.map_bind, PMF.bind_apply, PMF.bind_apply, PMF.map_comp, PMF.map_apply,
      ← tsum_add]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p.1 ∈ dom
    · simp only [Function.comp_def, hp, not_true_eq_false, decide_false, Bool.true_eq_false,
        ↓reduceIte, add_zero]
      refine le_of_eq (congrArg (P.firstMsg p * ·) ?_)
      have hmarg :
          ((PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
              (P.secondMsg p.2 (fOf table p.1)).map fun z => V.verify x ⟨p.1, fOf table p.1, z⟩) =
            (BitString.uniformList k).bind fun c =>
              (P.secondMsg p.2 c).map fun z => V.verify x ⟨p.1, c, z⟩ := by
        rw [← uniform_table_eval_apply dom k ⟨p.1, hp⟩, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun table => ?_)
        simp [fOf, hp]
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        using (congrArg (· true) hmarg).symm
    · simp only [Function.comp_def, hp, not_false_eq_true, decide_true, ↓reduceIte]
      have hle1 : ((BitString.uniformList k).bind fun c =>
          (P.secondMsg p.2 c).map fun z => V.verify x ⟨p.1, c, z⟩) true ≤ 1 := PMF.coe_le_one _ _
      calc P.firstMsg p * (((BitString.uniformList k).bind fun c =>
              (P.secondMsg p.2 c).map fun z => ⟨p.1, c, z⟩).map (V.verify x)) true
          ≤ P.firstMsg p * 1 := by
            refine mul_le_mul' le_rfl ?_
            simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hle1
        _ = P.firstMsg p := mul_one _
        _ ≤ _ := le_add_left le_rfl
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle_enn
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal
  linarith

/-- **Concrete Goldreich–Krawczyk completeness reduction** (averaging over random challenge
oracles): for any oracle-PPT simulator `S`, prover `P`, instance `x`, and slack `δ > 0`, there
exists a deterministic length-preserving challenge oracle `f` (`∀ a, (f a).length = V.chalLen
|(enc x)|`) whose distinguishing advantage under `V.verifyOracleDistinguisher` bounds the
completeness gap `Pr[V.honestAccept x P] - Pr[gkDecider enc V S x]` up to `δ`. -/
theorem exists_challengeOracle_gkDecider_completeness_gap {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver)
    {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) (x : α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : List Bool → List Bool,
      (∀ a, (f a).length = V.chalLen (enc x).length) ∧
      Pr[V.honestAccept x P] - Pr[gkDecider enc V S x] ≤
        (Game.advantage
          (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) f)
          (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x) f) : ℝ) +
          δ := by
  obtain ⟨cL, dL, hqbounds⟩ := (isOraclePPTOn_gkSimChecked V hS).query_bounds
  let L : ℕ := cL * ((enc x).length + 1) ^ dL
  let baseDom : Finset (List Bool) := (List.finite_length_lt Bool (L + 1)).toFinset
  have hbase : ∀ q : Unit × List Bool, q.2.length ≤ L → q.2 ∈ baseDom := fun q hq => by
    simp only [baseDom, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  obtain ⟨F, hF⟩ := exists_finset_prob_compl_le (P.firstMsg.map Prod.fst) hδ
  let dom : Finset (List Bool) := baseDom ∪ F
  have hdom : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2 ∈ dom) :=
    (hqbounds x).2.mono fun q hq => Finset.mem_union_left F (hbase q hq)
  let k := V.chalLen (enc x).length
  let fOf (table : dom → Fin k → Bool) : List Bool → List Bool := fun a =>
    if h : a ∈ dom then List.ofFn (table ⟨a, h⟩) else List.replicate k false
  have hvalid : ∀ table a, (fOf table a).length = k := fun table a => by
    dsimp only [fOf]
    split_ifs <;> simp
  have hdec_eq := eval_gkDecider_eq_uniform_table enc V S x dom hdom
  obtain ⟨table₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun table : dom → Fin k → Bool =>
      Game.advantage
        (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table))
        (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x) (fOf table)))
    Finset.univ_nonempty
  refine ⟨fOf table₀, hvalid table₀, ?_⟩
  have havg_adv :
      Game.advantage
        ((PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
          ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table))
        (ProbComp.eval (gkDecider enc V S x)) ≤
      Game.advantage
        (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table₀))
        (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x)
          (fOf table₀)) := by
    rw [hdec_eq]
    exact Game.advantage_bind_le_nnreal _ _ _ fun table => hmax table (Finset.mem_univ table)
  have havg_real :
      Pr[(PMF.uniformOfFintype (dom → Fin k → Bool)).bind fun table =>
          ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table)] -
        (Game.advantage
          (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) (fOf table₀))
          (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x)
            (fOf table₀)) : ℝ) ≤
        Pr[gkDecider enc V S x] := by
    have h1 := NNReal.coe_le_coe.mpr havg_adv
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h1
    linarith [(le_abs_self _).trans h1]
  have hcompl_dom : Pr[(P.firstMsg.map Prod.fst).map fun a => decide (a ∉ dom)] ≤ δ := by
    refine (prob_map_le_of_support (P.firstMsg.map Prod.fst) _ _ fun a _ ha => ?_).trans hF
    simp only [decide_eq_true_eq] at ha ⊢
    exact fun hmemF => ha (Finset.mem_union_right baseDom hmemF)
  have hhonest := prob_honestAccept_sub_le_uniform_table enc V P x dom
  linarith

/-- Helper: uniform bound over all deterministic challenge oracles yields `Pr[honestAccept] - ε ≤
Pr[gkDecider]`. -/
private theorem gkDecider_completeness_ge_of_bound {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver)
    {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) (x : α) (ε : ℝ≥0)
    (hadv : ∀ f : List Bool → List Bool,
      (∀ a, (f a).length = V.chalLen (enc x).length) →
      Game.advantage
        (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) f)
        (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x) f) ≤ ε) :
    Pr[V.honestAccept x P] - (ε : ℝ) ≤ Pr[gkDecider enc V S x] := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨f, hf, hgap⟩ := exists_challengeOracle_gkDecider_completeness_gap V P hS x hδ
  have hε : (Game.advantage
      (ThreeRoundVerifier.realDistinguishGame P (V.verifyOracleDistinguisher x) f)
      (ThreeRoundVerifier.simDistinguishGame (S x) (V.verifyOracleDistinguisher x) f) : ℝ) ≤
      (ε : ℝ) := NNReal.coe_le_coe.mpr (hadv f hf)
  linarith

/-! ### Flagship theorems: Goldreich–Krawczyk (1996) -/

/-- **Goldreich–Krawczyk (1996) general-gap impossibility theorem** ([GoldreichKrawczyk1996]):
if a language `L` has a 3-round public-coin interactive proof with completeness `c`, black-box
zero knowledge (`BlackBoxZeroKnowledge`), and soundness `s` such that for every polynomial query
bound `q`, `q n * s n + 1 / 2 ^ chalLen n` eventually stays below some constant `t < c`, then
`L ∈ BPP enc`. -/
theorem goldreichKrawczyk_mem_BPP_of_eventually_gap {α : Type} {enc : α ↪ List Bool}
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
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk (fun x tr => π.verifier.verifyOracleDistinguisher x tr)
      π.verifier.isOraclePPTOn_verifyOracleDistinguisher 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ht_ev
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 / (c - t))
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := (c + t) / 2) (s := t) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt) (by linarith)
    ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hn3 : N₃ ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    let ε : ℝ≥0 := (1 : ℝ≥0) / (((enc x).length : ℝ≥0) + 1) ^ 1
    have hcomp := gkDecider_completeness_ge_of_bound π.verifier (π.prover x) hS_ppt x ε
      (fun f hf => hN₁ (enc x).length hn1 x f hxL rfl hf)
    have hε_le : (ε : ℝ) ≤ (c - t) / 2 := by
      have hden : 2 / (c - t) < ((enc x).length : ℝ) + 1 := by
        have : (N₃ : ℝ) ≤ (enc x).length := by exact_mod_cast hn3
        linarith
      have hε_eq : (ε : ℝ) = 1 / (((enc x).length : ℝ) + 1) := by simp [ε]
      rw [hε_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2), one_mul]
      rw [div_lt_iff₀ (sub_pos.mpr htc)] at hden
      linarith
    linarith [π.complete x hxL]
  · intro x hxlen hxL
    have hn2 : N₂ ≤ (enc x).length := ((le_max_left _ _).trans (le_max_right _ _)).trans hxlen
    exact (gkDecider_soundness_le_add_inv_card π S hxL (hqbounds x).1).trans
      (hN₂ (enc x).length hn2)

/-- **Goldreich–Krawczyk (1996) impossibility theorem** ([GoldreichKrawczyk1996]):
any language `L` admitting a 3-round public-coin interactive proof with positive completeness
`c > 0`, negligible soundness (`π.NegligibleSoundness`), and black-box computational zero
knowledge (`BlackBoxZeroKnowledge`) belongs to `BPP enc`. -/
theorem goldreichKrawczyk_mem_BPP {α : Type} {enc : α ↪ List Bool}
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
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / c)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) hc]
  have hprod_ev := hprod_neg.eventually_le_inv_polynomial (p := fun _ => M)
    (PolynomiallyBounded.const M) (fun _ => hMpos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk (fun x tr => π.verifier.verifyOracleDistinguisher x tr)
      π.verifier.isOraclePPTOn_verifyOracleDistinguisher 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hprod_ev
  let N₀ : ℕ := max N₁ (max N₂ M)
  have hinvM : (1 : ℝ) / M ≤ c / 3 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 3), one_mul]
    rw [div_lt_iff₀ hc] at hM
    linarith
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := 2 * c / 3) (s := c / 3) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt)
    (by linarith) ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hnM : M ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    let ε : ℝ≥0 := (1 : ℝ≥0) / (((enc x).length : ℝ≥0) + 1) ^ 1
    have hcomp := gkDecider_completeness_ge_of_bound π.verifier (π.prover x) hS_ppt x ε
      (fun f hf => hN₁ (enc x).length hn1 x f hxL rfl hf)
    have hε_le : (ε : ℝ) ≤ c / 3 := by
      have hle_M : (M : ℝ) ≤ ((enc x).length : ℝ) + 1 := by
        have : (M : ℝ) ≤ (enc x).length := by exact_mod_cast hnM
        linarith
      have hε_eq : (ε : ℝ) = 1 / (((enc x).length : ℝ) + 1) := by simp [ε]
      rw [hε_eq]
      exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hMpos) hle_M).trans hinvM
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

/-- Contrapositive of `goldreichKrawczyk_mem_BPP`: no language outside `BPP enc` has a 3-round
public-coin black-box zero-knowledge proof with positive completeness and negligible soundness. -/
theorem not_exists_threeRoundBBZK_of_not_mem_BPP {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (hL : L ∉ BPP enc) {c : ℝ} (hc : 0 < c) :
    ¬ ∃ (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
        π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover :=
  fun ⟨_, π, hs, hzk⟩ => hL (goldreichKrawczyk_mem_BPP π hc hs hzk)

/-- **Goldreich–Krawczyk `NP ⊆ BPP` corollary**: if every language in `NP enc` admits a 3-round
public-coin black-box zero-knowledge interactive proof with positive completeness and negligible
soundness, then `NP enc ⊆ BPP enc`. -/
theorem NP_subset_BPP_of_forall_threeRoundBBZK {α : Type} {enc : α ↪ List Bool}
    (h : ∀ L ∈ NP enc, ∃ (c : ℝ) (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
      0 < c ∧ π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover) :
    NP enc ⊆ BPP enc := by
  intro L hL
  obtain ⟨c, s, π, hc, hs, hzk⟩ := h L hL
  exact goldreichKrawczyk_mem_BPP π hc hs hzk

/-! ### Non-vacuity and negative/boundary witnesses -/

/-- Trivial 3-round public-coin verifier for `headTrueLang`: uses challenge length `n` and accepts
iff `x.headD false = true`. -/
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
  refine ⟨S, hS_ppt, fun D _ _ => Filter.Eventually.of_forall fun n x f _ hx hf => ?_⟩
  have heq :
      ThreeRoundVerifier.realDistinguishGame (trivialThreeRoundProof.prover x) (D x) f =
        ThreeRoundVerifier.simDistinguishGame (S x) (D x) f := by
    have htake : (f []).take x.length = f [] := by
      have hlen : (f []).length = x.length := by
        have hx' : x.length = n := hx
        simpa [trivialThreeRoundProof, trivialThreeRoundVerifier, hx'] using hf []
      exact List.take_of_length_le hlen.le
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
  refine ⟨prover, fun hzk => hL ?_⟩
  obtain ⟨S, hS_ppt, hS_zk⟩ := hzk
  let D_dist : List Bool → ThreeRoundTranscript → FunctionOracleComp Unit Bool :=
    fun _ tr => pure (tr.response.headD false)
  have hD_ppt : IsOraclePPTOn (encProd encBits encThreeRoundTranscript) encBool
      (fun p => D_dist p.1 p.2) := by
    have hresp : ComputableInPolyTime (fun p : List Bool × ThreeRoundTranscript => p.2.response)
        (encProd encBits encThreeRoundTranscript) encBits :=
      encThreeRoundTranscript_response_polyTime (ComputableInPolyTime.snd _ _)
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
      polytime
    exact (hhead.comp hresp).isOraclePPTOn
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hS_zk D_dist hD_ppt 1)
  let decider : List Bool → ProbComp Bool := fun x =>
    (S x >>= D_dist x).run fun _ => pure []
  have hdec_ppt : IsPPTOn encBits encBool decider := by
    have hprog : IsOraclePPTOn encBits encBool (fun x => S x >>= D_dist x) :=
      hS_ppt.bind_with hD_ppt
    have hsub := hprog.run_interpret_preprocess_of_finite
      (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
      (prepare := id) (initial := fun _ => ())
      (handler := fun _ _ _ => pure ([], ()))
      ComputableInPolyTime.id'
      ((ComputableInPolyTime.const ([] : List Bool)).prod (ComputableInPolyTime.const ())).isPPTOn
      (ComputableInPolyTime.const ())
    refine (hsub.map (ComputableInPolyTime.fst _ _)).congr fun x => ?_
    have hread := ProbOracleComp.runWith_readOnly (State := Unit)
      (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure ([] : List Bool))
      (S x >>= D_dist x) ()
    have hfst := congrArg (PMF.map Prod.fst) hread
    have hfst' :
        (ProbOracleComp.runWith (State := Unit)
            (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure (([] : List Bool), ()))
            (S x >>= D_dist x) ()).map Prod.fst =
          ProbComp.eval ((S x >>= D_dist x).run fun _ => pure []) := by
      have hmap_id : PMF.map (Prod.fst ∘ fun a : Bool => (a, ()))
          (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle fun _ => PMF.pure [])
            (S x >>= D_dist x)) =
          OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle fun _ => PMF.pure [])
            (S x >>= D_dist x) := PMF.map_id _
      rw [PMF.map_comp] at hfst
      rw [hmap_id] at hfst
      simpa only [ProbOracleComp.eval_run, ProbComp.eval_pure, OracleComp.evalWith_eq_interpret,
        PMF.pure_map] using hfst
    simpa only [decider, id_eq, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbComp.eval_pure] using hfst'
  refine mem_BPP_of_isPPTOn_eventually_gap (D := decider) (c := 2 / 3) (s := 1 / 3)
    (N₀ := max N₁ 3) hdec_ppt (by norm_num) ?_ ?_
  · intro x hx hxL
    have hadv := hN₁ x.length ((le_max_left N₁ 3).trans hx) x (fun _ => []) trivial rfl
      (fun _ => rfl)
    have hreal : Pr[ThreeRoundVerifier.realDistinguishGame (prover x) (D_dist x) (fun _ => [])] =
        1 := by
      simp [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
        prover, D_dist, hxL]
    have hsim : Pr[ThreeRoundVerifier.simDistinguishGame (S x) (D_dist x) (fun _ => [])] =
        Pr[decider x] := rfl
    have h1 := NNReal.coe_le_coe.mpr hadv
    simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast,
      Game.coe_advantage, Game.coe_succProbability, hreal, hsim] at h1
    have hge3 : (3 : ℝ) ≤ x.length := by exact_mod_cast (le_max_right N₁ 3).trans hx
    have hinv : 1 / ((x.length : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith [(le_abs_self _).trans (h1.trans hinv)]
  · intro x hx hxL
    have hadv := hN₁ x.length ((le_max_left N₁ 3).trans hx) x (fun _ => []) trivial rfl
      (fun _ => rfl)
    have hreal : Pr[ThreeRoundVerifier.realDistinguishGame (prover x) (D_dist x) (fun _ => [])] =
        0 := by
      simp [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
        prover, D_dist, hxL]
    have hsim : Pr[ThreeRoundVerifier.simDistinguishGame (S x) (D_dist x) (fun _ => [])] =
        Pr[decider x] := rfl
    have h1 := NNReal.coe_le_coe.mpr hadv
    simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast,
      Game.coe_advantage, Game.coe_succProbability, hreal, hsim] at h1
    have hge3 : (3 : ℝ) ≤ x.length := by exact_mod_cast (le_max_right N₁ 3).trans hx
    have hinv : 1 / ((x.length : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith [(neg_le_abs _).trans (h1.trans hinv)]

end Cslib.Crypto.Impossibilities
