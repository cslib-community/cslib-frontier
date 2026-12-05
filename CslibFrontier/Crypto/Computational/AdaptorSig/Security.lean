/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdaptorSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.Negligible

/-!
# Random-oracle security of word-level Schnorr adaptor signatures

This module proves asymptotic computational security of the word-level Schnorr adaptor
signature operations in `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme` in the random-oracle
model under the standard discrete-logarithm assumption `PrimeOrderGroupFamily.DiscreteLog`, with
zero new hardness assumptions:

1. **Pre-signature existential unforgeability under chosen-message attack
   (`DiscreteLog.preSigEufCma_schnorrAdaptor`)**: every uniform oracle-PPT forger with adaptive
   signing and random-oracle access wins `preSigEufCmaGame` — outputting a fresh `(msg, stmt, wit,
   preSig)` passing `schnorrPreVerify` and `schnorrCommitBits (d, wit) = stmt` — with negligible
   probability, via a direct uniform oracle-PPT reduction `preSigToSigForger` to
   `DiscreteLog.eufCma_schnorrNativeROMScheme`.
2. **Full-oracle witness extractability (`DiscreteLog.witExt_schnorrAdaptor`)**: given a public
   key `pk` and a uniformly sampled challenge statement `stmtStar = F.encode d (tStar • g)`, every
   uniform oracle-PPT adversary with full adaptive access to `Sign`, arbitrary-statement `PreSign`,
   and `Hash` wins `adaptorWitExtGame` — outputting `(msg, ps, sig)` with `schnorrPreVerify` on
   `stmtStar`, `schnorrROMVerify`, and `sig.R = F.add (d, ps.R, stmtStar)` — with negligible
   probability, via a direct zero-rewinding uniform strict-PPT reduction `witExtToDLAdversary` to
   `F.DiscreteLog`.

**Scope.** These results reduce pre-signature unforgeability and adapted-signature witness
extractability to `PrimeOrderGroupFamily.DiscreteLog` (and
`DiscreteLog.eufCma_schnorrNativeROMScheme`), and combine with
`closeTo_schnorrAdapt_schnorrROMSign` (`2 / 2 ^ n` marginal unlinkability) in `Scheme.lean`. Full
`aEUF-CMA` for unadapted forgeries on previously pre-signed messages (whose response bitstrings
need not satisfy canonical strong unforgeability in `WordROM`) is outside the scope of these two
reductions.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.AdaptorOp`: signing, pre-signing, and hash oracle channels.
* `Cslib.Crypto.PrimeOrderGroupFamily.preSigEufCmaGame`: ROM pre-signature EUF-CMA experiment.
* `Cslib.Crypto.PrimeOrderGroupFamily.adaptorWitExtGame`: full-oracle witness-extractability
  experiment under a random challenge statement.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.preSigEufCma_schnorrAdaptor`: pre-signature
  EUF-CMA security under `F.DiscreteLog` (for computable group-description families).
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.witExt_schnorrAdaptor`: full-oracle witness
  extractability under `F.DiscreteLog`.

## References

This module formalizes an unregistered step; the adaptor-signature paper below is cited for
background context and is not yet registered in `references.bib`.

* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 and 19.2.2.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.AdaptorSig
open Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Oracle channel specification -/

/-- The oracle channels exposed to an adaptor witness-extractability adversary: standard
signing (`sign`), pre-signing (`preSign`), and random-oracle queries (`hash`). -/
inductive AdaptorOp
  | sign
  | preSign
  | hash
  deriving DecidableEq, Fintype

/-- Explicit `FinEnum` instance for `AdaptorOp`, providing the computable embedding
`encFinEnum AdaptorOp : AdaptorOp ↪ List Bool`. -/
instance instFinEnumAdaptorOp : FinEnum AdaptorOp :=
  FinEnum.ofList [.sign, .preSign, .hash] (fun op => by cases op <;> simp)

/-! ### Encodings -/

/-- Framing-aware encoding of a triple of bit strings `(x, y, z)`. -/
abbrev encBitsTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Framing-aware encoding of `(n, d, word)` security-parameter, group-description, and
element-word inputs. -/
abbrev encSecDescBits : (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-! ### 1. Pre-signature EUF-CMA security (`preSigEufCmaGame`) -/

/-- Random-oracle pre-signature EUF-CMA game for word-level Schnorr adaptor signatures: generate
`(pk, sk) ← schnorrSigKeyGen n d`, give `forger` `(d, pk)` and adaptive access to `Sign` and `H`
via `forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk`, and accept when the returned tuple
`(msg, stmt, wit, preSig)` passes `schnorrPreVerify`, satisfies `schnorrCommitBits (d, wit) = stmt`,
and `msg` was never submitted to `Sign`. -/
@[expose] noncomputable def preSigEufCmaGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) : Game := do
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((out, pairs), cache) ←
    ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
      (runLoggedForger (routeWordProgram (encBitString m)
        (do
          let (msg, stmt, wit, preSig) ← forger (d, pk)
          return (msg, encBitsTriple (stmt, wit, preSig))))) []
  let (msg, payload) := out
  let (decStmt, decWit, decPreSig) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode payload
  let (preOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk decStmt msg decPreSig) cache
  return (preOk && decide (F.schnorrCommitBits (d, decWit) = decStmt) &&
    !(pairs.map Prod.fst).contains msg)

/-- Reduction transforming a pre-signature EUF-CMA forger `forger` into a native Schnorr EUF-CMA
forger for `wordEufCmaGame`: forward `Sign` and `H` calls directly, and adapt the output
pre-signature with its returned witness word. -/
@[expose] def preSigToSigForger (description : ℕ → F.Desc)
    (forger : ℕ → F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool))
    (n : ℕ) (pk : List Bool) : WordOracleComp Bool (List Bool × List Bool) := do
  let d := description n
  let (msg, _stmt, wit, preSig) ← forger n (d, pk)
  return (msg, F.schnorrAdapt d preSig wit)

/-- When `description` is computable in polynomial time and `forger` is uniformly strict oracle-PPT,
the reduced signature forger `preSigToSigForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_preSigToSigForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {forger : ℕ → F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encSecDescBits
      (encProd encBits encBitsTriple)
      (fun input => forger input.1 input.2)) :
    IsOraclePPT (encProd encBits encBits) (F.preSigToSigForger description forger) := by
  have hrun : IsOraclePPTOn (encProd encUnary encBits)
      (encProd encBits (encProd encBits (encProd encBits encBits)))
      (fun input : ℕ × List Bool => forger input.1 (description input.1, input.2)) :=
    hforger.preprocess ((ComputableInPolyTime.fst encUnary encBits).prod
      ((hdesc.comp (ComputableInPolyTime.fst encUnary encBits)).prod
        (ComputableInPolyTime.snd encUnary encBits)))
  have hA := ComputableInPolyTime.fst (encProd encUnary encBits)
    (encProd encBits (encProd encBits (encProd encBits encBits)))
  have hB := ComputableInPolyTime.snd (encProd encUnary encBits)
    (encProd encBits (encProd encBits (encProd encBits encBits)))
  have hd := hdesc.comp ((ComputableInPolyTime.fst encUnary encBits).comp hA)
  have hmsg := (ComputableInPolyTime.fst encBits
    (encProd encBits (encProd encBits encBits))).comp hB
  have hrest := (ComputableInPolyTime.snd encBits
    (encProd encBits (encProd encBits encBits))).comp hB
  have hsw := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp hrest
  have hw := (ComputableInPolyTime.fst encBits encBits).comp hsw
  have hps := (ComputableInPolyTime.snd encBits encBits).comp hsw
  refine (hrun.bind_with (ComputableInPolyTime.isOraclePPTOn ?_)).isOraclePPT
  exact hmsg.prod (F.computableInPolyTime_schnorrAdapt.comp (hd.prod (hps.prod hw)))

/-- Routing + logging + adapting a `preSigToSigForger` call produces the same forger output pairs
and random-oracle cache as running `forger` directly, with `schnorrAdapt` applied to the final
signature. -/
private theorem runWith_preSigToSigForger (n : ℕ) (d : F.Desc) (m : ℕ) (sk pk : List Bool)
    (forger : F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) :
    ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
      (runLoggedForger (routeWordProgram (encBitString m)
        (do let out ← forger (d, pk); return (out.1, F.schnorrAdapt d out.2.2.2 out.2.2.1))))
      [] =
      (ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
        (runLoggedForger (routeWordProgram (encBitString m)
          (do
            let r ← forger (d, pk)
            return (r.1, encProd encBits (encProd encBits encBits) r.2)))) []).map
        (fun ((out, pairs), cache) =>
          let (_decStmt, decWit, decPreSig) :=
            (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode out.2
          (((out.1, F.schnorrAdapt d decPreSig decWit), pairs), cache)) := by
  simp only [routeWordProgram, runLoggedForger, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    Decoder.decode_enc]

/-- At canonical `pk = F.encode d u` and witness `wit` with `schnorrCommitBits (d, wit) = stmt`,
if `schnorrPreVerify d m (F.encode d u) stmt msg preSig` returns `true` at cache `cache`, then the
native Schnorr verifier returns `true` on `(msg, schnorrAdapt d preSig wit)` at the same cache
`cache` with probability `1` (`PMF` value on `true`). -/
private theorem schnorrNativeVerify_adapt_of_preVerify (n : ℕ) (d : F.Desc) (m : ℕ)
    (u : F.Carrier d) (msg stmt wit preSig : List Bool)
    (cache : List (List Bool × BitString m))
    (hwit : F.schnorrCommitBits (d, wit) = stmt) :
    ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) stmt msg preSig) cache).bind fun res =>
      PMF.pure res.1) true ≤
      ((OracleComp.interpret (oracle (BitString m))
        ((F.schnorrNativeROMScheme n d m).verify (F.encode d u) msg
          (F.schnorrAdapt d preSig wit))).run cache).bind (fun v => PMF.pure v.1) true := by
  have hstmt : stmt = F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d) :=
    hwit.symm.trans (F.schnorrCommitBits_eq_encode d wit)
  subst hstmt
  rw [show roWordReply m = fun q st => (oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)
    from rfl, F.runWith_schnorrPreVerify d (oracle (BitString m)) (F.encode d u)
    (F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d)) msg preSig cache]
  simp only [schnorrNativeROMScheme, schnorrEncodedROMScheme]
  rw [OracleComp.interpret_map, StateT.run_map]
  simp only [OracleComp.interpret_query, Functor.map, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, F.schnorrAdapt_eq_encScalar_ofBits d preSig wit, F.decode_schnorrAdapt]
  have hq : encProd encBits encBits
      (msg, F.add (d, ((Decoder.bits.pair Decoder.bits).decode preSig).1,
        F.schnorrCommitBits (d, F.encScalar d (ofBits wit : ZMod (F.order d))))) =
      encProd encBits encBits
        (msg, F.add (d, ((Decoder.bits.pair Decoder.bits).decode preSig).1,
          F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d))) := by
    rw [schnorrCommitBits_encScalar]
  rw [hq]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ans _ => ?_
  rcases ans with ⟨c, _⟩
  by_cases hpre : F.schnorrSigVerifyBits (d, F.encode d u, msg,
      (Decoder.bits.pair Decoder.bits).decode preSig, List.ofFn c) = true
  · set tz := (Decoder.bits.pair Decoder.bits).decode preSig
    obtain ⟨R, hR⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg tz.1 tz.2
      (List.ofFn c) hpre
    have hpreAlg : preVerify (F.generator d)
        (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) u msg
        ((ofBits wit : ZMod (F.order d)) • F.generator d)
        ⟨R, (ofBits tz.2 : ZMod (F.order d))⟩ := by
      have hpre' : F.schnorrSigVerifyBits (d, F.encode d u, msg, (tz.1, tz.2), List.ofFn c) =
          true := hpre
      rw [← hR, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hpre'
      exact hpre'
    have hsig := verify_adapt_of_preVerify hpreAlg (t := (ofBits wit : ZMod (F.order d)))
    simp only [verify, AdaptorSig.adapt] at hsig
    have hdec :
        F.add (d, tz.1, F.schnorrCommitBits (d, F.encScalar d (ofBits wit : ZMod (F.order d)))) =
        F.encode d (R + (ofBits wit : ZMod (F.order d)) • F.generator d) := by
      rw [← hR, schnorrCommitBits_encScalar, F.add_encode]
    rw [hpre, hdec]
    simp only [schnorrSigVerifyBits, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      encodeSchnorrVerify_encode, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, hsig, add_sub_cancel_right, decide_true, le_rfl]
  · simp [hpre]

/-- Pointwise win-probability domination: `preSigEufCmaGame` wins at most as often as
`wordEufCmaGame` of the reduced signature forger `preSigToSigForger`. -/
theorem succProbability_preSigEufCmaGame_le_wordEufCmaGame
    (description : ℕ → F.Desc) (m : ℕ)
    (forger : ℕ → F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.preSigEufCmaGame n (description n) m (forger n)) ≤
      Game.succProbability (wordEufCmaGame (encBitString m)
        (F.schnorrNativeROMScheme n (description n) m)
        (F.preSigToSigForger description forger n)) := by
  unfold Game.succProbability preSigEufCmaGame wordEufCmaGame worldGame
  simp only [eval_world_worldRealize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.succProbability_mono ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rw [eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, rfl⟩ := hkeys
  simp only [preSigToSigForger]
  rw [runWith_preSigToSigForger, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨⟨out, pairs⟩, cache⟩ _ => ?_
  let dec := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode out.2
  change ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify (description n) m
        (F.encode (description n) (α • F.generator (description n)))
        dec.1 out.1 dec.2.2) cache).bind fun res =>
      PMF.pure (res.1 && decide (F.schnorrCommitBits (description n, dec.2.1) = dec.1) &&
        !(pairs.map Prod.fst).contains out.1)) true ≤
    (((OracleComp.interpret (oracle (BitString m))
        ((F.schnorrNativeROMScheme n (description n) m).verify
          (F.encode (description n) (α • F.generator (description n))) out.1
          (F.schnorrAdapt (description n) dec.2.2 dec.2.1))).run cache).bind fun verified =>
      PMF.pure (verified.1 && !(pairs.map Prod.fst).contains out.1)) true
  by_cases hfresh : (pairs.map Prod.fst).contains out.1 = true
  · simp only [hfresh, Bool.not_true, Bool.and_false, PMF.bind_const, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte]
    exact le_rfl
  · have hfr : (pairs.map Prod.fst).contains out.1 = false := Bool.eq_false_iff.mpr hfresh
    by_cases hwit : F.schnorrCommitBits (description n, dec.2.1) = dec.1
    · simp only [hfr, Bool.not_false, hwit, decide_true, Bool.and_true]
      exact F.schnorrNativeVerify_adapt_of_preVerify n (description n) m (α • F.generator _)
        out.1 dec.1 dec.2.1 dec.2.2 cache hwit
    · have hwf : decide (F.schnorrCommitBits (description n, dec.2.1) = dec.1) = false :=
        decide_eq_false hwit
      simp only [hwf, Bool.and_false, Bool.false_and, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte]
      exact zero_le

/-- Helper deriving `PolynomiallyBounded` encoded description length from
`ComputableInPolyTime description encUnary F.encDesc`. -/
private theorem polynomiallyBounded_encDesc_of_computable {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) :
    PolynomiallyBounded fun n => (F.encDesc (description n)).length := by
  have hprod : ComputableInPolyTime (fun p : ℕ × Unit => description p.1)
      (encProd encUnary encUnit) F.encDesc := hdesc.comp (by fun_prop)
  exact hprod.polynomiallyBounded_length_prod
    (a := id) (b := fun _ => ())
    (PolynomiallyBounded.of_forall_le 1 1 fun n => by simp [encUnary_apply])
    (PolynomiallyBounded.const _)

/-- **Pre-signature EUF-CMA security under `PrimeOrderGroupFamily.DiscreteLog`**: for any
computable group-description family `description` and challenge width `width` satisfying
`2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`, every uniform
oracle-PPT pre-signature forger wins `preSigEufCmaGame` with negligible probability. -/
theorem DiscreteLog.preSigEufCma_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {forger : ℕ → F.Desc × List Bool →
      WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encSecDescBits
      (encProd encBits encBitsTriple)
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.preSigEufCmaGame n (description n) (width n) (forger n)) := by
  have hdescPB := polynomiallyBounded_encDesc_of_computable F hdesc
  have heuf := DiscreteLog.eufCma_schnorrNativeROMScheme (F := F) hDL hdescPB hwidth hwq hchallenge
  have hneg := heuf.negligible (F.preSigToSigForger description forger)
    (F.isOraclePPT_preSigToSigForger hdesc hforger)
  have hbound : ∀ n,
      Game.succProbability (F.preSigEufCmaGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n (description n) (width n))
        (F.preSigToSigForger description forger n)) :=
    fun n => F.succProbability_preSigEufCmaGame_le_wordEufCmaGame description (width n) forger n
  negligible using hbound

/-! ### 2. Full-oracle witness extractability (`adaptorWitExtGame`) -/

/-- The oracle handler for `adaptorWitExtGame`, serving `Sign`, arbitrary-statement `PreSign`,
and `Hash` queries against a shared `ROMSignature.oracle (BitString m)` cache. -/
@[expose] noncomputable def adaptorWitExtHandler (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool) :
    AdaptorOp × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool)
  | (.sign, msg), cache =>
    ProbOracleComp.runWith (roWordReply m) (F.schnorrROMSign n d m sk msg) cache
  | (.preSign, req), cache =>
    let sm := (Decoder.bits.pair Decoder.bits).decode req
    ProbOracleComp.runWith (roWordReply m) (F.schnorrPreSign n d m sk sm.1 sm.2) cache
  | (.hash, q), cache => roWordReply m ((), q) cache

/-- Random-oracle witness-extractability game (`WitExt`) under a random challenge statement:
draw `tStar ← uniform ZMod q`, `stmtStar := F.encode d (tStar • g)`, `(pk, sk) ← schnorrSigKeyGen`,
give `forger` `(d, pk, stmtStar)` and full adaptive access to `Sign`, arbitrary-statement `PreSign`,
and `H`, and accept when the output `(msg, ps, sig)` satisfies `schnorrPreVerify` on `stmtStar`,
`schnorrROMVerify`, and `sig.R = F.add (d, ps.R, stmtStar)`. -/
@[expose] noncomputable def adaptorWitExtGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool × List Bool →
      WordOracleComp AdaptorOp (List Bool × List Bool × List Bool)) : Game := do
  let tStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let stmtStar := F.encode d (tStar • F.generator d)
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((msg, ps, sig), cache) ← ProbOracleComp.runWith (F.adaptorWitExtHandler n d m sk)
    (forger (d, pk, stmtStar)) []
  let (preOk, cache₁) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk stmtStar msg ps) cache
  let (sigOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrROMVerify d m pk msg sig) cache₁
  let psR := ((Decoder.bits.pair Decoder.bits).decode ps).1
  let sigR := ((Decoder.bits.pair Decoder.bits).decode sig).1
  return (preOk && sigOk && decide (sigR = F.add (d, psR, stmtStar)))

/-- Closed `ProbComp` realization of `schnorrROMSign` against a list-based random-oracle cache
whose answers come from `BitString.sampleList m`. -/
private noncomputable def schnorrROMSignCached (n : ℕ) (d : F.Desc) (m : ℕ) (sk msg : List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let r ← F.sampleExp n d
  let nonce := (r % F.order d).bits
  let t := F.schnorrCommitBits (d, nonce)
  let (c, cache') ←
    memoize (fun _ => BitString.sampleList m) (encProd encBits encBits (msg, t)) cache
  return (encProd encBits encBits (t, F.schnorrRespondBits (d, sk, nonce, List.take m c)), cache')

/-- Closed `ProbComp` realization of `schnorrPreSign` against a list-based random-oracle cache. -/
private noncomputable def schnorrPreSignCached (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk stmt msg : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let r ← F.sampleExp n d
  let nonce := (r % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, nonce)
  let rPlusT := F.add (d, rPoint, stmt)
  let (c, cache') ← memoize (fun _ => BitString.sampleList m)
    (encProd encBits encBits (msg, rPlusT)) cache
  return (encProd encBits encBits
    (rPoint, F.schnorrRespondBits (d, sk, nonce, List.take m c)), cache')

/-- Closed `ProbComp` oracle handler substituting into `forger` inside `witExtToDLAdversary`. -/
private noncomputable def witExtClosedHandler (width : ℕ → ℕ)
    (caller : (ℕ × F.Desc × List Bool) × (List Bool × List Bool))
    (req : AdaptorOp × List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  let n := caller.1.1
  let d := caller.1.2.1
  let sk := caller.2.2
  match req.1 with
  | .sign => F.schnorrROMSignCached n d (width n) sk req.2 cache
  | .preSign =>
    let sm := (Decoder.bits.pair Decoder.bits).decode req.2
    F.schnorrPreSignCached n d (width n) sk sm.1 sm.2 cache
  | .hash => memoize (fun _ => BitString.sampleList (width n)) req.2 cache

/-- Direct zero-rewinding reduction from `adaptorWitExtGame` to `F.discreteLogGame`: generate
`(pk, sk) ← schnorrSigKeyGen`, simulate `forger` honestly using `sk` and a memoized random oracle
over `BitString.sampleList`, and extract the witness for `stmtStar` via `schnorrExtractWit`. -/
noncomputable def witExtToDLAdversary (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      WordOracleComp AdaptorOp (List Bool × List Bool × List Bool))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, stmtStar) := input
  let (pk, sk) ← F.schnorrSigKeyGen n d
  (fun ((_msg, ps, sig), _cache) => F.schnorrExtractWit d ps sig) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (witExtClosedHandler F width ((n, d, stmtStar), (pk, sk))))
      (forger n (d, pk, stmtStar))).run []

private abbrev WitExtCaller (F : PrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool)

private abbrev encWitExtCaller (F : PrimeOrderGroupFamily) : WitExtCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)

private theorem isPPTOn_witExtClosedHandler (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encHandlerCall (encWitExtCaller F) (encFinEnum AdaptorOp)
        (encMemoCache encBits encBits))
      (encProd encBits (encMemoCache encBits encBits))
      (fun ⟨caller, req, cache⟩ => witExtClosedHandler F width caller req cache) := by
  have hsign : IsPPTOn
      (encProd (encProd encUnary (encProd F.encDesc (encProd encBits encBits)))
        (encProd encBits (encMemoCache encBits encBits)))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p => F.schnorrROMSignCached p.1.1 p.1.2.1 (width p.1.1) p.1.2.2.2 p.2.1 p.2.2) := by
    ppt [schnorrROMSignCached]
  have hpre : IsPPTOn
      (encProd (encProd encUnary (encProd F.encDesc (encProd encBits encBits)))
        (encProd encBits (encMemoCache encBits encBits)))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p =>
        let sm := (Decoder.bits.pair Decoder.bits).decode p.2.1
        F.schnorrPreSignCached p.1.1 p.1.2.1 (width p.1.1) p.1.2.2.2 sm.1 sm.2 p.2.2) := by
    have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
    ppt [schnorrPreSignCached]
  have hhash : IsPPTOn
      (encProd (encWitExtCaller F) (encProd encBits (encMemoCache encBits encBits)))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p => memoize (fun _ => BitString.sampleList (width p.1.1.1)) p.2.1 p.2.2) := by
    ppt
  have h1 := ComputableInPolyTime.fst (encWitExtCaller F)
    (encProd (encProd (encFinEnum AdaptorOp) encBits) (encMemoCache encBits encBits))
  have h2 := ComputableInPolyTime.snd (encWitExtCaller F)
    (encProd (encProd (encFinEnum AdaptorOp) encBits) (encMemoCache encBits encBits))
  have h2p1 := (ComputableInPolyTime.fst (encProd (encFinEnum AdaptorOp) encBits)
    (encMemoCache encBits encBits)).comp h2
  have hop := (ComputableInPolyTime.fst (encFinEnum AdaptorOp) encBits).comp h2p1
  have h2a := (ComputableInPolyTime.snd (encFinEnum AdaptorOp) encBits).comp h2p1
  have h2b := (ComputableInPolyTime.snd (encProd (encFinEnum AdaptorOp) encBits)
    (encMemoCache encBits encBits)).comp h2
  have h1p1 := (ComputableInPolyTime.fst (encProd encUnary (encProd F.encDesc encBits))
    (encProd encBits encBits)).comp h1
  have hpSign := (((ComputableInPolyTime.fst encUnary (encProd F.encDesc encBits)).comp h1p1).prod
    (((ComputableInPolyTime.fst F.encDesc encBits).comp
      ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encBits)).comp h1p1)).prod
      ((ComputableInPolyTime.snd (encProd encUnary (encProd F.encDesc encBits))
        (encProd encBits encBits)).comp h1))).prod (h2a.prod h2b)
  have hb1 := (ComputableInPolyTime.of_finite (encIn := encFinEnum AdaptorOp)
    (encOut := encBool) (· == AdaptorOp.sign)).comp hop
  have hb2 := (ComputableInPolyTime.of_finite (encIn := encFinEnum AdaptorOp)
    (encOut := encBool) (· == AdaptorOp.preSign)).comp hop
  have hs := IsPPTOn.cond hb1 (hsign.preprocess hpSign)
    (IsPPTOn.cond hb2 (hpre.preprocess hpSign) (hhash.preprocess (h1.prod (h2a.prod h2b))))
  refine hs.congr fun ⟨⟨n, d, stmtStar⟩, ⟨⟨op, w⟩, cache⟩⟩ => ?_
  cases op <;> rfl

private theorem schnorrCommitBits_sampleExp_length_le :
    ∃ c e : ℕ, ∀ n (d : F.Desc) r,
      r ∈ (ProbComp.eval (F.sampleExp n d)).support →
      (F.schnorrCommitBits (d, (r % F.order d).bits)).length ≤
        c * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ e := by
  obtain ⟨c, e, hlen⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  refine ⟨c, e, fun n d r hr => ?_⟩
  have hsupp : (F.smul (d, r, F.encode d (F.generator d)), (r % F.order d).bits) ∈
      (ProbComp.eval (F.schnorrSigKeyGen n d)).support := by
    simp only [schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨r, hr, rfl⟩
  have hbound := hlen (n, d) _ hsupp
  have hleft : (F.smul (d, r, F.encode d (F.generator d))).length ≤
      (encProd encBits encBits
        (F.smul (d, r, F.encode d (F.generator d)), (r % F.order d).bits)).length := by
    enc_len
  have heq : F.schnorrCommitBits (d, (r % F.order d).bits) =
      F.smul (d, r, F.encode d (F.generator d)) := by
    simp only [schnorrCommitBits, ofBits_bits, F.smul_encode, ZMod.natCast_mod]
  rw [heq]
  exact hleft.trans hbound

private theorem add_schnorrCommitBits_length_le :
    ∃ c e : ℕ, ∀ n (d : F.Desc) stmt r,
      r ∈ (ProbComp.eval (F.sampleExp n d)).support →
      (F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length ≤
        c * (2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1) ^ e := by
  obtain ⟨c₁, e₁, hcom⟩ := F.schnorrCommitBits_sampleExp_length_le
  obtain ⟨c₂, e₂, hadd⟩ := F.computableInPolyTime_add.polyBounded_length.exists_le
  refine ⟨c₂ * (2 * c₁ + 3) ^ e₂, (e₁ + 1) * e₂ + e₂, fun n d stmt r hr => ?_⟩
  have h1 := hadd (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)
  have h2' : (F.schnorrCommitBits (d, (r % F.order d).bits)).length ≤
      c₁ * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) :=
    (hcom n d r hr).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right e₁ 1)))
  have hd : (F.encDesc d).length ≤ (encProd encUnary F.encDesc (n, d)).length := by enc_len
  have hdesc1 : (F.encDesc d).length + 1 ≤
      ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) :=
    (Nat.add_le_add_right hd 1).trans (Nat.le_self_pow (Nat.succ_ne_zero e₁) _)
  have hin : (encProd F.encDesc (encProd encBits encBits)
      (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length + 1 ≤
      (2 * c₁ + 3) * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) *
        (stmt.length + 1) := by
    have hpow1 : 1 ≤ ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlen : (encProd F.encDesc (encProd encBits encBits)
        (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length =
        2 * (F.encDesc d).length + 2 * (F.schnorrCommitBits (d, (r % F.order d).bits)).length +
          stmt.length + 2 := by enc_len
    nlinarith
  have hstep1 : ((encProd F.encDesc (encProd encBits encBits)
      (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length + 1) ^ e₂ ≤
      ((2 * c₁ + 3) * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) *
        (stmt.length + 1)) ^ e₂ := Nat.pow_le_pow_left hin e₂
  have hstep2 : ((2 * c₁ + 3) * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1) *
        (stmt.length + 1)) ^ e₂ =
      (2 * c₁ + 3) ^ e₂ *
        ((((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1)) ^ e₂ *
          (stmt.length + 1) ^ e₂) := by
    simp only [mul_pow, mul_assoc]
  have ha : (encProd encUnary F.encDesc (n, d)).length + 1 ≤
      2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1 := by omega
  have hb : stmt.length + 1 ≤
      2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1 := by omega
  have hstep3 : (((encProd encUnary F.encDesc (n, d)).length + 1) ^ (e₁ + 1)) ^ e₂ *
        (stmt.length + 1) ^ e₂ ≤
      (2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1) ^
        ((e₁ + 1) * e₂ + e₂) := by
    rw [← pow_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left hb _)
  calc (F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length
      ≤ c₂ * ((encProd F.encDesc (encProd encBits encBits)
          (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length + 1) ^ e₂ := h1
    _ ≤ c₂ * ((2 * c₁ + 3) ^ e₂ *
          (2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1) ^
            ((e₁ + 1) * e₂ + e₂)) := by
        gcongr
        exact hstep1.trans (hstep2 ▸ Nat.mul_le_mul_left _ hstep3)
    _ = c₂ * (2 * c₁ + 3) ^ e₂ *
          (2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1) ^
            ((e₁ + 1) * e₂ + e₂) := by ring

private theorem decode_pair_length_le :
    ∃ c e : ℕ, ∀ w : List Bool,
      ((Decoder.bits.pair Decoder.bits).decode w).1.length ≤ c * (w.length + 1) ^ e ∧
      ((Decoder.bits.pair Decoder.bits).decode w).2.length ≤ c * (w.length + 1) ^ e := by
  obtain ⟨c, e, hlen⟩ :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  refine ⟨c, e, fun w => ?_⟩
  have h1 : ((Decoder.bits.pair Decoder.bits).decode w).1.length ≤
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w)).length := by enc_len
  have h2 : ((Decoder.bits.pair Decoder.bits).decode w).2.length ≤
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w)).length := by enc_len
  exact ⟨h1.trans (hlen w), h2.trans (hlen w)⟩

private theorem eval_memoize {Key Value : Type} [BEq Key]
    (compute : Key → ProbComp Value) (key : Key) (cache : List (Key × Value)) :
    ProbComp.eval (memoize compute key cache) =
      memoize (fun k => ProbComp.eval (compute k)) key cache := by
  cases h : cache.lookup key <;>
    simp [memoize, h, ProbComp.eval_pure, PMF.map, Function.comp_def]

private theorem mem_support_memoize_sampleList_len {m : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} (hinv : ∀ e ∈ cache, e.2.length = m)
    {result : List Bool × List (List Bool × List Bool)}
    (hres : result ∈ (ProbComp.eval (memoize (fun _ => BitString.sampleList m) q cache)).support) :
    ∀ e ∈ result.2, e.2.length = m := by
  intro e he
  rw [eval_memoize] at hres
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hres with ⟨_, hEq⟩ | ⟨_, hv, hEq⟩
  · rw [hEq] at he; exact hinv e he
  · rw [hEq] at he
    rcases List.mem_cons.mp he with rfl | he'
    · rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv; exact hv
    · exact hinv e he'

private theorem preserve_witExtClosedHandler_sign (width : ℕ → ℕ)
    (cₛ eₛ : ℕ)
    (hcom : ∀ n d r, r ∈ (ProbComp.eval (F.sampleExp n d)).support →
      (F.schnorrCommitBits (d, (r % F.order d).bits)).length ≤
        cₛ * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ eₛ)
    {n : ℕ} {d : F.Desc} {sk w : List Bool} {cache : List (List Bool × List Bool)}
    (hinv : ∀ e ∈ cache, e.2.length = width n)
    {result : List Bool × List (List Bool × List Bool)}
    (hres : result ∈ (ProbComp.eval (F.schnorrROMSignCached n d (width n) sk w cache)).support) :
    (∀ e ∈ result.2, e.2.length = width n) ∧
      (encMemoCache encBits encBits result.2).length ≤
        (encMemoCache encBits encBits cache).length +
          4 * (2 * w.length + 2 * (cₛ * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ eₛ) +
            1) + 2 * width n + 3 := by
  simp only [schnorrROMSignCached, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨r, hr, ⟨c, cache'⟩, hc, hEq⟩ := hres
  rcases Prod.mk.inj hEq with ⟨_, rfl⟩
  rw [eval_memoize] at hc
  have hval : ∀ (_ : Unit) v, v ∈ (ProbComp.eval (BitString.sampleList (width n))).support →
      (encBits v).length ≤ width n := fun _ v hv => by
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv; exact hv.le
  have h3 := memoize_cache_growth_le encBits encBits
    (fun _ => ProbComp.eval (BitString.sampleList (width n)))
    (encProd encBits encBits (w, F.schnorrCommitBits (d, (r % F.order d).bits)))
    cache (width n) (hval ()) (c, result.2) hc
  simp only [encBits_apply] at h3
  rw [length_encProd encBits encBits] at h3
  simp only [encBits_apply] at h3
  have hlen := hcom n d r hr
  have hlen2 := mem_support_memoize_sampleList_len hinv (by rw [← eval_memoize] at hc; exact hc)
  dsimp only at hlen2
  exact ⟨hlen2, h3.trans (by nlinarith)⟩

private theorem preserve_witExtClosedHandler_preSign (width : ℕ → ℕ)
    (cₐ eₐ c_dec e_dec : ℕ)
    (hadd : ∀ n d stmt r, r ∈ (ProbComp.eval (F.sampleExp n d)).support →
      (F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt)).length ≤
        cₐ * (2 * ((encProd encUnary F.encDesc (n, d)).length + stmt.length) + 1) ^ eₐ)
    (hdec : ∀ w : List Bool,
      ((Decoder.bits.pair Decoder.bits).decode w).1.length ≤ c_dec * (w.length + 1) ^ e_dec ∧
      ((Decoder.bits.pair Decoder.bits).decode w).2.length ≤ c_dec * (w.length + 1) ^ e_dec)
    {n : ℕ} {d : F.Desc} {sk w : List Bool} {cache : List (List Bool × List Bool)}
    (hinv : ∀ e ∈ cache, e.2.length = width n)
    {result : List Bool × List (List Bool × List Bool)}
    (hres : result ∈ (ProbComp.eval
      (let sm := (Decoder.bits.pair Decoder.bits).decode w
      F.schnorrPreSignCached n d (width n) sk sm.1 sm.2 cache)).support) :
    (∀ e ∈ result.2, e.2.length = width n) ∧
      (encMemoCache encBits encBits result.2).length ≤
        (encMemoCache encBits encBits cache).length +
          4 * (2 * (c_dec * (w.length + 1) ^ e_dec) +
            2 * (cₐ * (2 * ((encProd encUnary F.encDesc (n, d)).length +
              c_dec * (w.length + 1) ^ e_dec) + 1) ^ eₐ) + 1) +
          2 * width n + 3 := by
  simp only [schnorrPreSignCached, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨r, hr, ⟨c, cache'⟩, hc, hEq⟩ := hres
  rcases Prod.mk.inj hEq with ⟨_, rfl⟩
  let sm := (Decoder.bits.pair Decoder.bits).decode w
  rw [eval_memoize] at hc
  have hval : ∀ (_ : Unit) v, v ∈ (ProbComp.eval (BitString.sampleList (width n))).support →
      (encBits v).length ≤ width n := fun _ v hv => by
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv; exact hv.le
  have h3 := memoize_cache_growth_le encBits encBits
    (fun _ => ProbComp.eval (BitString.sampleList (width n)))
    (encProd encBits encBits (sm.2, F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), sm.1)))
    cache (width n) (hval ()) (c, result.2) hc
  simp only [encBits_apply] at h3
  rw [length_encProd encBits encBits] at h3
  simp only [encBits_apply] at h3
  obtain ⟨hsm1, hsm2⟩ := hdec w
  change sm.1.length ≤ c_dec * (w.length + 1) ^ e_dec at hsm1
  change sm.2.length ≤ c_dec * (w.length + 1) ^ e_dec at hsm2
  have ha := hadd n d sm.1 r hr
  have hapow : (2 * ((encProd encUnary F.encDesc (n, d)).length + sm.1.length) + 1) ^ eₐ ≤
      (2 * ((encProd encUnary F.encDesc (n, d)).length +
        c_dec * (w.length + 1) ^ e_dec) + 1) ^ eₐ :=
    Nat.pow_le_pow_left (by omega) eₐ
  have ha' : (F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), sm.1)).length ≤
      cₐ * (2 * ((encProd encUnary F.encDesc (n, d)).length +
        c_dec * (w.length + 1) ^ e_dec) + 1) ^ eₐ :=
    ha.trans (Nat.mul_le_mul_left cₐ hapow)
  have hlen2 := mem_support_memoize_sampleList_len hinv (by rw [← eval_memoize] at hc; exact hc)
  dsimp only at hlen2
  exact ⟨hlen2, h3.trans (by omega)⟩

private theorem preserve_witExtClosedHandler (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ g : WitExtCaller F → List Bool → ℕ,
      PolyBounded
        (fun pair : WitExtCaller F × List Bool =>
          (encProd (encWitExtCaller F) encBits pair).length)
        (fun pair => g pair.1 pair.2) ∧
      ∀ caller req cache,
        (∀ e ∈ cache, e.2.length = width caller.1.1) →
        ∀ result ∈ (ProbComp.eval (witExtClosedHandler F width caller req cache)).support,
          (∀ e ∈ result.2, e.2.length = width caller.1.1) ∧
          (encMemoCache encBits encBits result.2).length ≤
            (encMemoCache encBits encBits cache).length + g caller req.2 := by
  obtain ⟨cₐ, eₐ, hadd⟩ := F.add_schnorrCommitBits_length_le
  obtain ⟨cₛ, eₛ, hcom⟩ := F.schnorrCommitBits_sampleExp_length_le
  obtain ⟨c_dec, e_dec, hdec⟩ := decode_pair_length_le
  let g (caller : WitExtCaller F) (w : List Bool) : ℕ :=
    4 * (2 * (c_dec * (w.length + 1) ^ e_dec) + 2 * w.length +
      2 * (cₐ * (2 * ((encProd encUnary F.encDesc (caller.1.1, caller.1.2.1)).length +
          c_dec * (w.length + 1) ^ e_dec) + 1) ^ eₐ +
        cₛ * ((encProd encUnary F.encDesc (caller.1.1, caller.1.2.1)).length + 1) ^ eₛ) + 1) +
      2 * width caller.1.1 + 3
  refine ⟨g, ?_, fun caller req cache hinv result hres => ?_⟩
  · dsimp only [g]
    have hwb : PolyBounded (fun p : WitExtCaller F × List Bool =>
        (encProd (encWitExtCaller F) encBits p).length)
        (fun p => width p.1.1.1) := by
      have hp := hwidth.polyBounded_length
      have hlen : ∀ n, width n ≤ (encUnary (width n)).length := fun n => by
        simp [encUnary_apply]
      have hin : PolyBounded (fun p : WitExtCaller F × List Bool =>
          (encProd (encWitExtCaller F) encBits p).length)
          (fun p => (encUnary p.1.1.1).length) := by
        dsimp only [encWitExtCaller]; growth_poly
      exact (hp.comp hin).mono fun _ => hlen _
    dsimp only [encWitExtCaller]; growth_poly
  · rcases caller with ⟨⟨n, d, stmtStar⟩, ⟨pk, sk⟩⟩
    rcases req with ⟨op, w⟩
    cases op with
    | hash =>
      simp only [witExtClosedHandler] at hres
      rw [eval_memoize] at hres
      have hval : ∀ (_ : Unit) v, v ∈ (ProbComp.eval (BitString.sampleList (width n))).support →
          (encBits v).length ≤ width n := fun _ v hv => by
        rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv; exact hv.le
      have h3 := memoize_cache_growth_le encBits encBits
        (fun _ => ProbComp.eval (BitString.sampleList (width n))) w cache (width n) (hval ())
        result hres
      rw [← eval_memoize] at hres
      simp only [encBits_apply] at h3
      refine ⟨mem_support_memoize_sampleList_len hinv hres, h3.trans ?_⟩
      dsimp only [g]
      omega
    | sign =>
      obtain ⟨h1, h2⟩ := preserve_witExtClosedHandler_sign F width cₛ eₛ hcom hinv hres
      refine ⟨h1, h2.trans ?_⟩
      dsimp only [g]
      omega
    | preSign =>
      obtain ⟨h1, h2⟩ :=
        preserve_witExtClosedHandler_preSign F width cₐ eₐ c_dec e_dec hadd hdec hinv hres
      refine ⟨h1, h2.trans ?_⟩
      dsimp only [g]
      omega

/-- The witness-extractability reduction `witExtToDLAdversary` is uniformly strict PPT in the
discrete-logarithm input `(n, (d, stmtStar))`. -/
theorem isPPTOn_witExtToDLAdversary (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      WordOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encBitsTriple
      (fun input => forger input.1 input.2)) :
    IsPPTOn F.encSecDescBits encBits
      (fun input => F.witExtToDLAdversary width forger input.1 input.2) := by
  obtain ⟨g, hg, hpres⟩ := preserve_witExtClosedHandler F width hwidth
  have hprep : ComputableInPolyTime
      (fun c : WitExtCaller F => (c.1.1, (c.1.2.1, c.2.1, c.1.2.2)))
      (encWitExtCaller F)
      (encProd encUnary (encProd F.encDesc (encProd encBits encBits))) := by
    dsimp only [encWitExtCaller]
    fun_prop
  have hsub := hforger.run_interpret_preprocess_of_bounded_growth
    (input := encWitExtCaller F) (operationEncoding := encFinEnum AdaptorOp)
    (stateEncoding := encMemoCache encBits encBits)
    (handler := witExtClosedHandler F width) hprep (isPPTOn_witExtClosedHandler F width hwidth)
    (ComputableInPolyTime.const []) (fun c cache => ∀ e ∈ cache, e.2.length = width c.1.1)
    (fun _ _ he => by simp at he) hg hpres
  have hkeyArg : ComputableInPolyTime (fun input : ℕ × F.Desc × List Bool => (input.1, input.2.1))
      (encProd encUnary (encProd F.encDesc encBits)) (encProd encUnary F.encDesc) := by
    fun_prop
  have hkey : IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd encBits encBits) (fun input => F.schnorrSigKeyGen input.1 input.2.1) := by
    have h0 := F.isPPTOn_schnorrSigKeyGen.preprocess hkeyArg
    dsimp only [Function.comp_def] at h0
    exact h0
  have hfext : ComputableInPolyTime
      (fun pair : WitExtCaller F ×
        ((List Bool × List Bool × List Bool) × List (List Bool × List Bool)) =>
        F.schnorrExtractWit pair.1.1.2.1 pair.2.1.2.1 pair.2.1.2.2)
      (encProd (encWitExtCaller F)
        (encProd (encProd encBits (encProd encBits encBits)) (encMemoCache encBits encBits)))
      encBits := by
    have hproj : ComputableInPolyTime
        (fun pair : WitExtCaller F ×
          ((List Bool × List Bool × List Bool) × List (List Bool × List Bool)) =>
          (pair.1.1.2.1, pair.2.1.2.1, pair.2.1.2.2))
        (encProd (encWitExtCaller F)
          (encProd (encProd encBits (encProd encBits encBits)) (encMemoCache encBits encBits)))
        (encProd F.encDesc (encProd encBits encBits)) := by
      dsimp only [encWitExtCaller]
      fun_prop
    have h0 := F.computableInPolyTime_schnorrExtractWit.comp hproj
    dsimp only [Function.comp_def] at h0
    exact h0
  have hcont := hsub.map_with
    (f := fun p out => F.schnorrExtractWit p.1.2.1 out.1.2.1 out.1.2.2) hfext
  refine (hkey.keep_input.bind hcont).congr fun ⟨n, input⟩ => ?_
  simp only [witExtToDLAdversary, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]

/-- Encode a typed `BitString m` hash cache into a bit-word hash cache. -/
private def encodeROCache {m : ℕ} (c : List (List Bool × BitString m)) :
    List (List Bool × List Bool) :=
  c.map (Prod.map id List.ofFn)

private theorem beq_list_bool (a b : List Bool) :
    @BEq.beq (List Bool) List.instBEq a b =
      @BEq.beq (List Bool) instBEqOfDecidableEq a b :=
  Bool.eq_iff_iff.mpr (by rw [@beq_iff_eq _ List.instBEq _, @beq_iff_eq _ instBEqOfDecidableEq _])

private theorem lookup_encodeROCache {m : ℕ} (c : List (List Bool × BitString m)) (q : List Bool) :
    @List.lookup _ _ List.instBEq q (encodeROCache c) =
      (@List.lookup _ _ instBEqOfDecidableEq q c).map List.ofFn := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [encodeROCache, List.map_cons, List.lookup, Prod.map_apply, id_eq]
    rw [beq_list_bool q k]
    cases @BEq.beq (List Bool) instBEqOfDecidableEq q k with
    | true => simp
    | false => simpa only [encodeROCache] using ih

private theorem memoize_sampleList_encodeROCache {m : ℕ} (q : List Bool)
    (c : List (List Bool × BitString m)) :
    (oracle (BitString m) q c).map (fun (ans, c') => (List.ofFn ans, encodeROCache c')) =
      ProbComp.eval (memoize (fun _ => BitString.sampleList m) q (encodeROCache c)) := by
  rw [oracle]
  dsimp only [Cslib.memoize]
  rw [@lookup_encodeROCache m c q]
  cases hl : @List.lookup _ _ instBEqOfDecidableEq q c with
  | some ans =>
    simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind]
  | none =>
    simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, encodeROCache]
    rfl

private theorem adaptorHandler_encodeROCache (width : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (sk pk stmtStar : List Bool) (req : AdaptorOp × List Bool)
    (c : List (List Bool × BitString (width n))) :
    (F.adaptorWitExtHandler n d (width n) sk req c).map
        (fun (ans, c') => (ans, encodeROCache c')) =
      ProbComp.eval
        (witExtClosedHandler F width ((n, d, stmtStar), (pk, sk)) req (encodeROCache c)) := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash =>
    simpa [adaptorWitExtHandler, witExtClosedHandler, roWordReply, PMF.map_comp, Prod.map_apply,
      Function.comp_def] using memoize_sampleList_encodeROCache w c
  | sign =>
    simp only [adaptorWitExtHandler, witExtClosedHandler, schnorrROMSignCached, schnorrROMSign,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [← memoize_sampleList_encodeROCache]
    simp [roWordReply, PMF.map_bind, Function.comp_def]
  | preSign =>
    simp only [adaptorWitExtHandler, witExtClosedHandler, schnorrPreSignCached, schnorrPreSign,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [← memoize_sampleList_encodeROCache]
    simp [roWordReply, PMF.map_bind, Function.comp_def]

private theorem witExt_verify_le_extract_eq (d : F.Desc) (m : ℕ)
    (u : F.Carrier d) (tStar : ZMod (F.order d))
    (msg ps sig : List Bool) (cache : List (List Bool × BitString m)) :
    ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u)
        (F.encode d (tStar • F.generator d)) msg ps) cache).bind fun preRes =>
      (ProbOracleComp.runWith (roWordReply m)
        (F.schnorrROMVerify d m (F.encode d u) msg sig) preRes.2).bind fun sigRes =>
        PMF.pure (preRes.1 && sigRes.1 &&
          decide (((Decoder.bits.pair Decoder.bits).decode sig).1 =
            F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
              F.encode d (tStar • F.generator d))))) true ≤
      PMF.pure (decide ((ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar))
        true := by
  by_cases hext : (ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar
  · simp only [hext, decide_true, PMF.pure_apply, ↓reduceIte]
    exact PMF.coe_le_one _ true
  · have hrhs :
        PMF.pure (decide ((ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar))
          true = 0 := by
      simp [hext]
    rw [hrhs]
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨preOk, cache₁⟩ hpre => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨sigOk, cache₂⟩ hsig => ?_
    rw [PMF.pure_apply]
    split_ifs with hwin
    · have hwin' : (preOk && sigOk && decide (((Decoder.bits.pair Decoder.bits).decode sig).1 =
          F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
            F.encode d (tStar • F.generator d)))) = true := hwin.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
      rcases hwin' with ⟨⟨rfl, rfl⟩, hR⟩
      exact absurd (F.ofBits_schnorrExtractWit_eq_of_verify d m u tStar
        msg ps sig cache cache₁ cache₂ hpre hsig hR) hext
    · rfl

/-- Pointwise win-probability domination: every winning run of `adaptorWitExtGame` induces an
exact witness extraction in `F.discreteLogGame` of `witExtToDLAdversary`. -/
theorem succProbability_adaptorWitExtGame_le_discreteLogGame
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      WordOracleComp AdaptorOp (List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.adaptorWitExtGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.witExtToDLAdversary width forger) n) := by
  unfold Game.succProbability adaptorWitExtGame discreteLogGame witExtToDLAdversary
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine Game.succProbability_mono ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun tStar _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rw [eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, rfl⟩ := hkeys
  dsimp only
  let d := description n
  let m := width n
  let pk := F.encode d (α • F.generator d)
  let stmt := F.encode d (tStar • F.generator d)
  have hsim : (ProbOracleComp.runWith (F.adaptorWitExtHandler n d m (F.encScalar d α))
      (forger n (d, pk, stmt)) []).map (fun (out, c') => (out, encodeROCache c')) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (witExtClosedHandler F width ((n, d, stmt), (pk, F.encScalar d α))))
        (forger n (d, pk, stmt))).run []) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_map_state _ _ encodeROCache
      (fun q c => F.adaptorHandler_encodeROCache width n d (F.encScalar d α) pk stmt q c) _ []
  have hmrg : (ProbOracleComp.runWith (F.adaptorWitExtHandler n d m (F.encScalar d α))
      (forger n (d, pk, stmt)) []).map
      (fun p => decide ((ofBits (F.schnorrExtractWit d p.1.2.1 p.1.2.2) : ZMod (F.order d)) =
        tStar)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (witExtClosedHandler F width ((n, d, stmt), (pk, F.encScalar d α))))
        (forger n (d, pk, stmt))).run [])).bind
      (fun p => PMF.pure (decide ((ofBits (F.schnorrExtractWit d p.1.2.1 p.1.2.2) :
        ZMod (F.order d)) = tStar))) := by
    have := congrArg (PMF.map fun p : (List Bool × List Bool × List Bool) ×
        List (List Bool × List Bool) =>
      decide ((ofBits (F.schnorrExtractWit d p.1.2.1 p.1.2.2) : ZMod (F.order d)) = tStar)) hsim
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using this
  have hle : (ProbOracleComp.runWith (F.adaptorWitExtHandler n d m (F.encScalar d α))
      (forger n (d, pk, stmt)) []).bind (fun ⟨out, cache⟩ =>
        (ProbOracleComp.runWith (roWordReply m)
          (F.schnorrPreVerify d m pk stmt out.1 out.2.1) cache).bind fun preRes =>
          (ProbOracleComp.runWith (roWordReply m)
            (F.schnorrROMVerify d m pk out.1 out.2.2) preRes.2).bind fun sigRes =>
            PMF.pure (preRes.1 && sigRes.1 &&
              decide (((Decoder.bits.pair Decoder.bits).decode out.2.2).1 =
                F.add (d, ((Decoder.bits.pair Decoder.bits).decode out.2.1).1, stmt)))) true ≤
      ((ProbOracleComp.runWith (F.adaptorWitExtHandler n d m (F.encScalar d α))
        (forger n (d, pk, stmt)) []).map (fun p =>
          decide ((ofBits (F.schnorrExtractWit d p.1.2.1 p.1.2.2) : ZMod (F.order d)) =
            tStar))) true := by
    rw [← PMF.bind_pure_comp]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨msg, ps, sig⟩, cache⟩ _ => ?_
    exact F.witExt_verify_le_extract_eq d m (α • F.generator d) tStar msg ps sig cache
  rw [hmrg] at hle
  dsimp only [d, m, pk, stmt] at hle
  exact hle

/-- **Full-oracle witness extractability under `PrimeOrderGroupFamily.DiscreteLog`**: for any
group-description family `description` and computable challenge width `width`, every uniform
oracle-PPT adversary with adaptive `Sign`, arbitrary-statement `PreSign`, and `Hash` access wins
`adaptorWitExtGame` with negligible probability. -/
theorem DiscreteLog.witExt_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      WordOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encBitsTriple
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.adaptorWitExtGame n (description n) (width n) (forger n)) := by
  have hbreak := hDL (F.witExtToDLAdversary width forger)
    (F.isPPTOn_witExtToDLAdversary width hwidth hforger)
  have hbound : ∀ n,
      Game.succProbability (F.adaptorWitExtGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.witExtToDLAdversary width forger) n) :=
    fun n => F.succProbability_adaptorWitExtGame_le_discreteLogGame description width forger n
  negligible using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
