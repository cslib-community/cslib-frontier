/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and SUF/EUF separation for word-RO signatures

This module complements `CslibFrontier.Crypto.Computational.Signature.WordRandomOracle` with:

* `succWithin_wordEufCmaGame_of_wordSufCmaGame`: concrete `Game.SuccWithin` transfer showing that
  concrete strong unforgeability (`wordSufCmaGame`) implies concrete existential unforgeability
  (`wordEufCmaGame`) for any resource predicate `Within` and error surface `ε`.
* `tweakForger`: an explicit 1-signing-query malleability forger that queries `msg n` on the
  signing channel (reading up to `replyBound n` bits) and outputs `(msg n, tweak n pk sig)`. It
  unconditionally gives `wordEufCmaGame = PMF.pure false` while achieving `wordSufCmaGame =
  PMF.pure true` whenever `tweak` yields a distinct accepting signature from the signing call's
  fresh-cache execution, giving both concrete (`Game.SuccWithin`) and asymptotic (`¬ SUFCMA`)
  separations.

## Main definitions

* `Cslib.Crypto.Protocols.ROMSignature.tweakForger`: 1-signing-query signature-tweaking
  word forger.

## Main results

* `Cslib.Crypto.Protocols.ROMSignature.succWithin_wordEufCmaGame_of_wordSufCmaGame`: concrete
  `wordSufCmaGame` security implies concrete `wordEufCmaGame` security.
* `Cslib.Crypto.Protocols.ROMSignature.withinAllQueries_tweakForger`: `tweakForger` makes at most
  `1` external query on every public key.
* `Cslib.Crypto.Protocols.ROMSignature.isOraclePPT_tweakForger`: `tweakForger` is uniformly
  strict oracle PPT when `replyBound`, `msg`, and `tweak` are polynomial-time computable.
* `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_tweakForger`: `tweakForger` always loses
  `wordEufCmaGame` (`PMF.pure false`).
* `Cslib.Crypto.Protocols.ROMSignature.wordSufCmaGame_tweakForger_eq_one`: `tweakForger` wins
  `wordSufCmaGame` with probability `1` (`PMF.pure true`) under verifiable distinct signature
  tweaking.
* `Cslib.Crypto.Protocols.ROMSignature.not_succWithin_wordSufCmaGame_of_malleable`: concrete
  `Game.SuccWithin` SUF-CMA refutation for any resource predicate satisfied by `tweakForger` and
  bound strictly below `1`.
* `Cslib.Crypto.Protocols.ROMSignature.not_sufCma_of_malleable`: asymptotic `¬ SUFCMA` separation
  from frequently malleable signatures.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Games 13.1–13.2 and Definitions 13.2–13.3.
-/

public section

namespace Cslib.Crypto.Protocols.ROMSignature

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete SUF-CMA to EUF-CMA implication -/

/-- Concrete SUF-CMA security implies concrete EUF-CMA security for any resource predicate `Within`
and concrete error bound `ε`: every EUF-CMA forgery is already a fresh-pair SUF-CMA forgery. -/
theorem succWithin_wordEufCmaGame_of_wordSufCmaGame {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type} {Resource : Type*}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {Within : ℕ → Resource →
      (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsuf : Game.SuccWithin
      (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε) :
    Game.SuccWithin
      (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε :=
  fun n r forger hw =>
    (succProbability_wordEufCmaGame_le_wordSufCmaGame (digestEncoding n) (scheme n)
      (forger n)).trans (hsuf n r forger hw)

/-! ### 1-query SUF-CMA vs. EUF-CMA separation witness -/

/-- A 1-signing-query word forger that requests a signature on `msg n` (reading up to
`replyBound n` bits) and outputs the tweaked candidate `(msg n, tweak n pk sig)`. It makes `1`
signing query and `0` hash queries. -/
@[expose] def tweakForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) :
    ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query (false, msg n)
    return (msg n, tweak n pk sig)

/-- `tweakForger` makes at most `1` external query on every public key (`Game.WithinAllQueries`). -/
theorem withinAllQueries_tweakForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (tweakForger replyBound msg tweak) := by
  intro pk
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (false, msg n))).bind fun _ => .pure _ 0

/-- `tweakForger` is uniformly strict oracle PPT whenever `replyBound`, `msg`, and `tweak` are
polynomial-time computable. -/
theorem isOraclePPT_tweakForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    {msg : ℕ → List Bool} (hmsg : ComputableInPolyTime msg encUnary encBits)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    IsOraclePPT (encProd encBits encBits) (tweakForger replyBound msg tweak) := by
  unfold tweakForger
  change IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
    fun p : ℕ × List Bool => do
      let sig ← List.take (replyBound p.1) <$> ProbOracleComp.query (false, msg p.1)
      return (msg p.1, tweak p.1 p.2 sig)
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · exact ComputableInPolyTime.isOraclePPTOn (by fun_prop)

private theorem run_logSigning_inl_nil {Digest : Type} (msg : List Bool) :
    (logSigning (M := List Bool) (Query := List Bool) (Sig := List Bool) (Digest := Digest)
      (.inl msg)).run [] =
      (ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (.inl msg)) >>= fun sig => pure (sig, [(msg, sig)]) := rfl

private theorem eval_worldGame_tweakForger_eq_pure {Digest SK : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (accept : Bool → List Bool × List Bool → List (List Bool × List Bool) → Bool)
    (b : Bool)
    (hb : ∀ keys ∈ scheme.keyGen.support,
      ∀ sc ∈ (scheme.signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 (msg n) sc)).run []).support,
      ∀ ver ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.verify keys.1 (msg n) (tweak n keys.1 (out.1.take (replyBound n))))).run
          out.2).support,
        accept ver.1 (msg n, tweak n keys.1 (out.1.take (replyBound n))) [(msg n, out.1)] = b) :
    worldGame scheme (fun pk => routeWordProgram digestEncoding
        (tweakForger replyBound msg tweak n pk)) accept = PMF.pure b := by
  unfold worldGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [eval_world_worldRealize]
  simp only [routeWordProgram, tweakForger, runLoggedForger, liftOracleForger,
    wordQuery, ProbOracleComp.query, interp_norm, pmf_norm]
  rw [run_logSigning_inl_nil]
  simp only [runWith_norm, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    forgerWorldImpl, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sc hsc => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ver hver => ?_
  exact congrArg PMF.pure (hb (pk, sk) hkeys sc hsc out hout ver hver)

/-- `tweakForger` never wins `wordEufCmaGame` (`PMF.pure false`) because its output message `msg n`
was queried to the signing oracle. -/
theorem wordEufCmaGame_tweakForger {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    wordEufCmaGame digestEncoding scheme (tweakForger replyBound msg tweak n) = PMF.pure false :=
  eval_worldGame_tweakForger_eq_pure digestEncoding scheme replyBound msg tweak n _ false
    fun _ _ _ _ _ _ _ _ => by simp [List.contains_eq_mem]

/-- `tweakForger` wins `wordSufCmaGame` with probability `1` (`PMF.pure true`) whenever for every
supported keypair `(pk, sk)` and every reachable fresh-cache signing execution `(sig, cache')` on
`msg n`, `sig.length ≤ replyBound n`, `tweak n pk sig ≠ sig`, and `scheme.verify pk (msg n)
(tweak n pk sig)` returns `true` from `cache'`. -/
theorem wordSufCmaGame_tweakForger_eq_one {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (htweak : ∀ keys ∈ scheme.keyGen.support,
      ∀ sc ∈ (scheme.signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle Digest)
          (scheme.verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true) :
    wordSufCmaGame digestEncoding scheme (tweakForger replyBound msg tweak n) = PMF.pure true :=
  eval_worldGame_tweakForger_eq_pure digestEncoding scheme replyBound msg tweak n _ true
    fun keys hkeys sc hsc out hout ver hver => by
      obtain ⟨hlen, hne, hv⟩ := htweak keys hkeys sc hsc out hout
      have htake : out.1.take (replyBound n) = out.1 := List.take_of_length_le hlen
      rw [htake] at hver ⊢
      simp [hv ver hver, hne, List.contains_eq_mem]

/-- Concrete SUF-CMA non-security from malleable signatures: for any resource predicate `Within`
satisfied by `tweakForger replyBound msg tweak` at some `(n, r)` with `ε n r < 1` where
`tweakForger` tweaks honest signatures on `msg n` into distinct valid ones, `Game.SuccWithin`
fails for `wordSufCmaGame`. -/
theorem not_succWithin_wordSufCmaGame_of_malleable {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type} {Resource : Type*}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {replyBound : ℕ → ℕ} {msg : ℕ → List Bool} {tweak : ℕ → List Bool → List Bool → List Bool}
    {Within : ℕ → Resource →
      (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (tweakForger replyBound msg tweak))
    (htweak : ∀ keys ∈ (scheme n).keyGen.support,
      ∀ sc ∈ ((scheme n).signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle (Digest n))
        ((scheme n).sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle (Digest n))
          ((scheme n).verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (tweakForger replyBound msg tweak) hwithin ?_
  rw [Game.succProbability,
    wordSufCmaGame_tweakForger_eq_one (digestEncoding n) (scheme n) replyBound msg tweak n htweak,
    PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact hlt

/-- Asymptotic `¬ SUFCMA` separation from polynomial-time computable signature tweaking: if
`replyBound`, `msg`, and `tweak` are polynomial-time computable and frequently produce a valid
distinct signature from fresh-cache signing executions, the scheme family is not `SUFCMA`. -/
theorem not_sufCma_of_malleable {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool) (tweak : ℕ → List Bool → List Bool → List Bool)
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (htweakPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (scheme n).keyGen.support,
      ∀ sc ∈ ((scheme n).signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle (Digest n))
        ((scheme n).sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle (Digest n))
          ((scheme n).verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true) :
    ¬ SUFCMA digestEncoding scheme := by
  intro hsuf
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsuf.negligible (tweakForger replyBound msg tweak)
      (isOraclePPT_tweakForger hbound hmsg htweakPoly))
  refine htweak.mono fun n hn => ?_
  rw [Game.succProbability,
    wordSufCmaGame_tweakForger_eq_one (digestEncoding n) (scheme n) replyBound msg tweak n hn,
    PMF.pure_apply_self, ENNReal.toNNReal_one]

end Cslib.Crypto.Protocols.ROMSignature
