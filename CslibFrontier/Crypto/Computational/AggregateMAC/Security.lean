/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.AggregateMAC.Scheme
public import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
# Aggregate Message Authentication Codes: adaptive PRF security and boundaries

Adaptive existential unforgeability under chosen-message attack for the word-level Katz–Lindell
additive XOR aggregate MAC in both the single-key (`AggMacEUFCMA`) and constant-count `t`-sender
multi-key (`AggMacMultiEUFCMA`) settings, reduced in the standard model to `PseudorandomFunction`.

## Main definitions

* `Cslib.Crypto.AggregateMAC.AggMacForger`, `aggMacSigningOracle`, `aggMacEufCmaGame`,
  `AggMacEUFCMA`: single-key adaptive batch aggregate-MAC game and security notion with
  odd-multiplicity freshness `hasOddFreshEntry`.
* `Cslib.Crypto.AggregateMAC.MultiAggMacForger`, `aggMacMultiSigningOracle`,
  `aggMacMultiEufCmaGame`, `AggMacMultiEUFCMA`: `t`-sender multi-key adaptive aggregate-MAC game
  and security notion.
* `Cslib.Crypto.AggregateMAC.aggMacChannelLogHandler`, `aggMacChannelCore`,
  `prfToAggMacDistinguisher`, `prfToAggMacMultiDistinguisher`: shared channel-indexed and
  specialized PRF distinguishers reducing aggregate-MAC forgery to real-vs-ideal PRF distinction.

## Main results

* `Cslib.Crypto.AggregateMAC.isOraclePPT_prfToAggMacDistinguisher`,
  `isOraclePPT_prfToAggMacMultiDistinguisher`: strict `IsOraclePPT` certificates for both
  reductions.
* `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacDistinguisher`,
  `isQueryBounded_prfToAggMacMultiDistinguisher`: explicit query-count bounds `Q + L`.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_le`,
  `PseudorandomFunction.aggMacEufCma`: concrete `Adv_PRF + 1 / 2 ^ n` and asymptotic single-key
  EUF-CMA theorems.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacMultiEufCmaGame_le`,
  `PseudorandomFunction.aggMacMultiEufCma`: concrete hybrid `∑ j < t, Adv_PRF + 1 / 2 ^ n` and
  asymptotic multi-key EUF-CMA theorems for fixed sender count `t`.
* `Cslib.Crypto.AggregateMAC.aggMac_dup_forgery_succProbability`, `aggMac_xor_cancel_forgery`,
  `aggMac_subset_xor_forgery`, `aggMac_zero_width_boundary`, `not_aggMacEufCma_constZero`,
  `not_aggMacMultiEufCma_constZero`: sharpness counterexamples for odd multiplicity, unqueried
  entry freshness, zero-bit tags, and non-vacuity of `PseudorandomFunction`.

## Scope

The multi-key security theorem `PseudorandomFunction.aggMacMultiEufCma` quantifies over a fixed
constant number of senders `t : ℕ` (matching `PseudorandomFunction.multiKey_constantCount`) before
quantifying over the PPT adversary. No section or theorem locators from the CT-RSA 2008 paper are
cited (`locator not verified`).

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, CT-RSA 2008.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateMAC

open Turing.MultiTapeTM
open Cslib.Probability
open Cslib.Crypto.Primitives.AggregateMAC
open scoped NNReal ENNReal

/-! ### Games and adversary interfaces -/

/-- A single-key adaptive aggregate-MAC forger with access to a `Unit`-indexed signing oracle,
outputting a candidate batch of messages and a single combined tag. -/
abbrev AggMacForger :=
  ℕ → List Bool → WordOracleComp Unit (List (List Bool) × List Bool)

/-- Signing oracle for the single-key word aggregate MAC at security parameter `n`: queries of
length `n` are tagged via `aggMacTagWord` and prepended to the query log; all other queries return
`[]` without logging. -/
noncomputable def aggMacSigningOracle (family : List Bool → List Bool → List Bool)
    (n : ℕ) (key : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) := fun queried =>
  if request.2.length == n then
    pure (aggMacTagWord family n key request.2, request.2 :: queried)
  else
    pure ([], queried)

/-- Single-key adaptive aggregate-MAC unforgeability game (`AggMacEUFCMA`): sample a uniform
`n`-bit key, run the forger with the signing oracle, and accept iff the returned `(batch, tag)`
verifies and contains an unqueried message of odd multiplicity (`hasOddFreshEntry`). -/
noncomputable def aggMacEufCmaGame (family : List Bool → List Bool → List Bool)
    (adversary : AggMacForger) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  let ((batch, tag), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (aggMacSigningOracle family n key))
    (adversary n [])).run []
  pure (aggMacVerifyWord family n key batch tag && hasOddFreshEntry queried batch)

/-- Single-key adaptive aggregate-MAC existential unforgeability against all strict `IsOraclePPT`
forgers. -/
def AggMacEUFCMA (family : List Bool → List Bool → List Bool) : Prop :=
  ∀ adversary : AggMacForger, IsOraclePPT encAggForgery adversary →
    Negligible (fun n => Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)))

/-- A `t`-sender adaptive multi-key aggregate-MAC forger with oracle channels `Fin t`, outputting
a batch of `(sender, msg)` pairs and a single combined tag. -/
abbrev MultiAggMacForger (t : ℕ) :=
  ℕ → List Bool → WordOracleComp (Fin t) (List (Fin t × List Bool) × List Bool)

/-- Multi-key signing oracle at security parameter `n` under concatenated `n`-bit sender keys
`keys`: queries `(i, msg)` with `msg.length == n` are answered via `aggMacMultiTagWord` and
logged; all other queries return `[]` without logging. -/
noncomputable def aggMacMultiSigningOracle (family : List Bool → List Bool → List Bool)
    {t : ℕ} (n : ℕ) (keys : List Bool) (request : Fin t × List Bool) :
    StateT (List (Fin t × List Bool)) ProbComp (List Bool) := fun queried =>
  if request.2.length == n then
    pure (aggMacMultiTagWord family n keys request, request :: queried)
  else
    pure ([], queried)

/-- Multi-key (`t`-sender) adaptive aggregate-MAC unforgeability game (`AggMacMultiEUFCMA`). -/
noncomputable def aggMacMultiEufCmaGame (family : List Bool → List Bool → List Bool)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) : ProbComp Bool := do
  let keys ← BitString.sampleList (t * n)
  let ((batch, tag), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (aggMacMultiSigningOracle family n keys))
    (adversary n [])).run []
  pure (aggMacMultiVerifyWord family n keys batch tag && hasOddFreshEntry queried batch)

/-- Adaptive multi-key aggregate-MAC existential unforgeability for a fixed sender count `t`
against all strict `IsOraclePPT` forgers. -/
def AggMacMultiEUFCMA (family : List Bool → List Bool → List Bool) (t : ℕ) : Prop :=
  ∀ adversary : MultiAggMacForger t, IsOraclePPT (encMultiAggForgery t) adversary →
    Negligible (fun n =>
      Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)))

/-! ### Shared channel-indexed PRF reduction -/

/-- Stateful logging handler forwarding `n`-bit oracle calls on channel `k : K` to an external
word oracle, truncating replies to `n` bits and recording each valid `(k, msg)` request. -/
def aggMacChannelLogHandler (K : Type) (n : ℕ) (request : K × List Bool) :
    StateT (List (K × List Bool)) (WordOracleComp K) (List Bool) := fun queried =>
  if request.2.length == n then
    (fun tag => (tag, request :: queried)) <$> (List.take n <$> ProbOracleComp.query request)
  else
    pure ([], queried)

/-- Channel-indexed PRF distinguisher core: runs `adversary n aux` while logging `n`-bit signing
queries, checks `hasOddFreshEntry` and declared word widths, and verifies the aggregate tag by
re-querying each batch entry on the external oracle. -/
noncomputable def aggMacChannelCore {K : Type} [DecidableEq K]
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool))
    (n : ℕ) (aux : List Bool) : WordOracleComp K Bool := do
  let ((batch, tag), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (aggMacChannelLogHandler K n))
    (adversary n aux)).run []
  if batch.all (fun e => e.2.length == n) && (tag.length == n) &&
      hasOddFreshEntry queried batch then
    let tags ← batch.mapM (fun e => List.take n <$> ProbOracleComp.query e)
    pure (aggMacCombineWord n tags == tag)
  else
    pure false

/-- Embed a single-key aggregate-MAC forger into the `Unit`-channel interface expected by
`aggMacChannelCore`. -/
def singleToChannelForger (adversary : AggMacForger) :
    ℕ → List Bool → WordOracleComp Unit (List (Unit × List Bool) × List Bool) :=
  fun n aux => (fun p => (p.1.map ((), ·), p.2)) <$> adversary n aux

/-- PRF distinguisher induced by a single-key `AggMacForger`. -/
noncomputable def prfToAggMacDistinguisher (adversary : AggMacForger) : OracleDistinguisher :=
  aggMacChannelCore (singleToChannelForger adversary)

/-- Multi-key PRF distinguisher induced by a `t`-sender `MultiAggMacForger t`. -/
noncomputable def prfToAggMacMultiDistinguisher (t : ℕ) (adversary : MultiAggMacForger t) :
    MultiKeyDistinguisher t :=
  aggMacChannelCore adversary

/-! ### Strict oracle PPT and query-count certificates -/

private theorem isOraclePPT_singleToChannelForger {adversary : AggMacForger}
    (hadversary : IsOraclePPT encAggForgery adversary) :
    IsOraclePPT (encProd (encList (encProd encUnit encBits)) encBits)
      (singleToChannelForger adversary) := by
  refine hadversary.on.map ?_
  have hunit : ComputableInPolyTime (fun _ : List Bool => ()) encBits encUnit :=
    ComputableInPolyTime.const ()
  have hmap : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => p.1.map (fun m => ((), m)))
      encAggForgery (encList (encProd encUnit encBits)) := by
    apply ComputableInPolyTime.mapWithInput (.fst _ _)
    exact (hunit.comp (.snd _ _)).prod (.snd _ _)
  exact hmap.prod (.snd _ _)

private theorem isOraclePPTOn_aggMacChannelLogHandler {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encK (encList (encProd encK encBits)))
      (encProd encBits (encList (encProd encK encBits)))
      (fun ⟨caller, request, queried⟩ => aggMacChannelLogHandler K caller.1 request queried) := by
  let encH := encHandlerCall (encProd encUnary encBits) encK (encList (encProd encK encBits))
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (K × List Bool) × List (K × List Bool) =>
        p.2.1.2.length == p.1.1)
      encH encBool := by
    fun_prop
  have htrue : IsOraclePPTOn encH (encProd encBits (encList (encProd encK encBits)))
      (fun p : (ℕ × List Bool) × (K × List Bool) × List (K × List Bool) =>
        (fun tag => (tag, p.2.1 :: p.2.2)) <$>
          (List.take p.1.1 <$> ProbOracleComp.query p.2.1)) := by
    have hq : IsOraclePPTOn encH encBits
        (fun p : (ℕ × List Bool) × (K × List Bool) × List (K × List Bool) =>
          List.take p.1.1 <$> ProbOracleComp.query p.2.1) :=
      IsOraclePPTOn.query_take_with
        (op := fun p : (ℕ × List Bool) × (K × List Bool) × List (K × List Bool) => p.2.1.1)
        (request := fun p => p.2.1.2) (limit := fun p => p.1.1)
        (by fun_prop) (by fun_prop) (by fun_prop)
    refine hq.map_with ?_
    have hst : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (K × List Bool) × List (K × List Bool)) × List Bool =>
          q.1.2.1 :: q.1.2.2)
        (encProd encH encBits) (encList (encProd encK encBits)) :=
      (ComputableInPolyTime.cons (encProd encK encBits)).comp (by fun_prop)
    exact (ComputableInPolyTime.snd encH encBits).prod hst
  have hfalse : IsOraclePPTOn encH (encProd encBits (encList (encProd encK encBits)))
      (fun p : (ℕ × List Bool) × (K × List Bool) × List (K × List Bool) =>
        (pure ([], p.2.2) : WordOracleComp K (List Bool × List (K × List Bool)))) :=
    ComputableInPolyTime.isOraclePPTOn
      ((ComputableInPolyTime.const ([] : List Bool)).prod
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  exact IsOraclePPTOn.cond hcond htrue hfalse

private theorem isOraclePPTOn_phase1 {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)}
    (hadversary : IsOraclePPT (encProd (encList (encProd encK encBits)) encBits) adversary) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encProd (encList (encProd encK encBits)) encBits) (encList (encProd encK encBits)))
      (fun caller => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (aggMacChannelLogHandler K caller.1))
        (adversary caller.1 caller.2)).run []) := by
  have : Fintype K := Fintype.ofFinite K
  let kBound : ℕ := Finset.univ.sup (fun k : K => (encK k).length)
  let resources : (ℕ × List Bool) → List Bool → ℕ :=
    fun caller req => caller.1 + 2 * (2 * kBound + req.length + 2) + 2
  let encR := encProd (encProd encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encR encUnary := by
    fun_prop
  have hreq : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.length)
      encR encUnary := by
    fun_prop
  have hinner : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => 2 * kBound + p.2.length + 2) encR encUnary :=
    ((ComputableInPolyTime.const (2 * kBound)).unary_add' hreq).unary_add'
      (ComputableInPolyTime.const 2)
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => resources p.1 p.2)
      encR encUnary :=
    (hn.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hinner)).unary_add'
      (ComputableInPolyTime.const 2)
  refine IsOraclePPT.run_interpret_preprocess_open
    (operationEncoding := encK) (stateEncoding := encList (encProd encK encBits))
    (prepare := fun caller => caller) (initial := fun _ => [])
    (handler := fun caller req queried => aggMacChannelLogHandler K caller.1 req queried)
    (resources := resources)
    hadversary (ComputableInPolyTime.id') (isOraclePPTOn_aggMacChannelLogHandler encK)
    (ComputableInPolyTime.const []) (fun _ _ => True) (fun _ => trivial) hres ?_
  intro caller req queried _ result hresmem
  dsimp only [aggMacChannelLogHandler] at hresmem
  split_ifs at hresmem with hlen
  · obtain ⟨tag, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresmem
    obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
    have hk : (encK req.1).length ≤ kBound :=
      Finset.le_sup (f := fun k : K => (encK k).length) (Finset.mem_univ req.1)
    have hpair : (encProd encK encBits req).length ≤ 2 * kBound + req.2.length + 2 := by
      simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encBits_apply]
      omega
    refine ⟨trivial, (List.length_take_le _ _).trans (by dsimp [resources]; omega), ?_⟩
    simp only [Turing.MultiTapeTM.encList_cons, List.length_append,
      Turing.MultiTapeTM.length_delimit]
    dsimp only [resources]
    omega
  · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hresmem
    subst hresmem
    exact ⟨trivial, by simp, by simp⟩

private structure ChannelVerifyInput (K : Type) where
  param : ℕ
  batch : List (K × List Bool)
  tag : List Bool
  queried : List (K × List Bool)

private enc_structure encChannelVerifyInput (K : Type) (encK : K ↪ List Bool) :
    ChannelVerifyInput K where
  param : encUnary, batch : (encList (encProd encK encBits)), tag : encBits,
  queried : (encList (encProd encK encBits))

private theorem isOraclePPTOn_phase1_packed {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)}
    (hadversary : IsOraclePPT (encProd (encList (encProd encK encBits)) encBits) adversary) :
    IsOraclePPTOn (encProd encUnary encBits) (encChannelVerifyInput K encK) (fun caller => do
      let ((batch, tag), queried) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (aggMacChannelLogHandler K caller.1))
        (adversary caller.1 caller.2)).run []
      pure (⟨caller.1, batch, tag, queried⟩ : ChannelVerifyInput K)) := by
  refine (isOraclePPTOn_phase1 encK hadversary).bind_with ?_
  exact (by fun_prop : ComputableInPolyTime
    (fun q : (ℕ × List Bool) × (List (K × List Bool) × List Bool) × List (K × List Bool) =>
      (⟨q.1.1, q.2.1.1, q.2.1.2, q.2.2⟩ : ChannelVerifyInput K))
    (encProd (encProd encUnary encBits)
      (encProd (encProd (encList (encProd encK encBits)) encBits)
        (encList (encProd encK encBits))))
    (encChannelVerifyInput K encK)).isOraclePPTOn

private theorem isOraclePPTOn_aggMacChannelCore_true {K : Type} [Finite K] [DecidableEq K]
    [Nonempty K] (encK : K ↪ List Bool) :
    IsOraclePPTOn (encChannelVerifyInput K encK) encBool
      (fun v : ChannelVerifyInput K => do
        let tags ← v.batch.mapM (fun e => List.take v.param <$> ProbOracleComp.query e)
        pure (aggMacCombineWord v.param tags == v.tag)) := by
  have htags : IsOraclePPTOn (encChannelVerifyInput K encK) (encList encBits)
      (fun v : ChannelVerifyInput K =>
        v.batch.mapM (fun e => List.take v.param <$> ProbOracleComp.query e)) := by
    refine IsOraclePPTOn.mapM_with_of_bounded_output (Classical.arbitrary K, [])
      (by fun_prop) ?_
      (by fun_prop : ComputableInPolyTime (fun v : ChannelVerifyInput K => v.param)
        (encChannelVerifyInput K encK) encUnary)
      fun v _ r hr => ?_
    · exact IsOraclePPTOn.query_take_with
        (op := fun q : ChannelVerifyInput K × (K × List Bool) => q.2.1)
        (request := fun q => q.2.2) (limit := fun q => q.1.param)
        (by fun_prop) (by fun_prop) (by fun_prop)
    · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact List.length_take_le _ _
  have hdo : (fun v : ChannelVerifyInput K => do
        let tags ← v.batch.mapM
          (fun e => List.take v.param <$>
            ProbOracleComp.query (spec := fun _ : K × List Bool => List Bool) e)
        pure (aggMacCombineWord v.param tags == v.tag)) =
      (fun v => (fun tags => aggMacCombineWord v.param tags == v.tag) <$>
        v.batch.mapM
          (fun e => List.take v.param <$>
            ProbOracleComp.query (spec := fun _ : K × List Bool => List Bool) e)) := by
    funext v
    simp only [map_eq_pure_bind]
  rw [hdo]
  refine htags.map_with ?_
  have hcomb := computableInPolyTime_aggMacCombineWord
    (encIn := encProd (encChannelVerifyInput K encK) (encList encBits))
    (n := fun q => q.1.param) (tags := fun q => q.2) (by fun_prop) (.snd _ _)
  fun_prop

private theorem isOraclePPTOn_aggMacChannelCore_nonempty {K : Type} [Finite K] [DecidableEq K]
    [Nonempty K] (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)}
    (hadversary : IsOraclePPT (encProd (encList (encProd encK encBits)) encBits) adversary) :
    IsOraclePPT encBool (aggMacChannelCore adversary) := by
  have hcond : ComputableInPolyTime
      (fun v : ChannelVerifyInput K =>
        v.batch.all (fun e => e.2.length == v.param) && (v.tag.length == v.param) &&
          hasOddFreshEntry v.queried v.batch)
      (encChannelVerifyInput K encK) encBool := by
    have hall : ComputableInPolyTime
        (fun v : ChannelVerifyInput K => v.batch.all (fun e => e.2.length == v.param))
        (encChannelVerifyInput K encK) encBool := by
      apply ComputableInPolyTime.allWithInput (by fun_prop)
      fun_prop
    have hfresh := computableInPolyTime_hasOddFreshEntry
      (encIn := encChannelVerifyInput K encK) (encA := encProd encK encBits)
      (queried := fun v => v.queried) (batch := fun v => v.batch) (by fun_prop) (by fun_prop)
    fun_prop
  have hfalse : IsOraclePPTOn (encChannelVerifyInput K encK) encBool
      (fun _ : ChannelVerifyInput K => (pure false : WordOracleComp K Bool)) :=
    (by fun_prop : ComputableInPolyTime (fun _ : ChannelVerifyInput K => false)
      (encChannelVerifyInput K encK) encBool).isOraclePPTOn
  have heq : (fun caller : ℕ × List Bool => aggMacChannelCore adversary caller.1 caller.2) =
      (fun caller => (do
        let v ← (do
          let ((batch, tag), queried) ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (aggMacChannelLogHandler K caller.1))
            (adversary caller.1 caller.2)).run []
          pure (⟨caller.1, batch, tag, queried⟩ : ChannelVerifyInput K))
        if v.batch.all (fun e => e.2.length == v.param) && (v.tag.length == v.param) &&
            hasOddFreshEntry v.queried v.batch then
          let tags ← v.batch.mapM (fun e => List.take v.param <$> ProbOracleComp.query e)
          pure (aggMacCombineWord v.param tags == v.tag)
        else
          pure false)) := by
    funext ⟨n, aux⟩
    simp only [aggMacChannelCore, bind_assoc, pure_bind]
  rw [IsOraclePPT, heq]
  exact (isOraclePPTOn_phase1_packed encK hadversary).bind
    (IsOraclePPTOn.cond hcond (isOraclePPTOn_aggMacChannelCore_true encK) hfalse)

private theorem isOraclePPTOn_aggMacChannelCore {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)}
    (hadversary : IsOraclePPT (encProd (encList (encProd encK encBits)) encBits) adversary) :
    IsOraclePPT encBool (aggMacChannelCore adversary) := by
  by_cases hne : Nonempty K
  · exact isOraclePPTOn_aggMacChannelCore_nonempty encK hadversary
  · have hEmpty : IsEmpty K := not_nonempty_iff.mp hne
    have hphase1 := isOraclePPTOn_phase1 encK hadversary
    have hpt : ∀ n aux, aggMacChannelCore adversary n aux = (do
        let _ ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (aggMacChannelLogHandler K n))
          (adversary n aux)).run []
        pure false) := by
      intro n aux
      dsimp only [aggMacChannelCore]
      simp only [Bind.bind]
      refine congrArg (PFunctor.FreeM.bind _) (funext fun x => ?_)
      rcases x with ⟨⟨batch, tag⟩, queried⟩
      cases batch with
      | nil => simp [hasOddFreshEntry]
      | cons e _ => exact IsEmpty.elim hEmpty e.1
    have heq : (fun caller : ℕ × List Bool => aggMacChannelCore adversary caller.1 caller.2) =
        fun caller => (do
          let _ ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (aggMacChannelLogHandler K caller.1))
            (adversary caller.1 caller.2)).run []
          pure false) := funext fun ⟨n, aux⟩ => hpt n aux
    rw [IsOraclePPT, heq]
    exact hphase1.bind
      (ComputableInPolyTime.isOraclePPTOn (ComputableInPolyTime.const false))

/-- `prfToAggMacDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_prfToAggMacDistinguisher {adversary : AggMacForger}
    (hadversary : IsOraclePPT encAggForgery adversary) :
    IsOraclePPT encBool (prfToAggMacDistinguisher adversary) :=
  isOraclePPTOn_aggMacChannelCore encUnit (isOraclePPT_singleToChannelForger hadversary)

/-- `prfToAggMacMultiDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_prfToAggMacMultiDistinguisher {t : ℕ} {adversary : MultiAggMacForger t}
    (hadversary : IsOraclePPT (encMultiAggForgery t) adversary) :
    IsOraclePPT encBool (prfToAggMacMultiDistinguisher t adversary) :=
  isOraclePPTOn_aggMacChannelCore (encFinEnum (Fin t)) hadversary

private theorem support_run_interpret_first {K α σ : Type}
    (handler : (K × List Bool) → StateT σ (WordOracleComp K) (List Bool))
    (prog : WordOracleComp K α) (s₀ : σ) {out : α × σ}
    (hmem : out ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        handler)
      prog).run s₀).support) :
    out.1 ∈ prog.support := by
  induction prog using OracleComp.induction generalizing s₀ with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.support,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp [OracleComp.support]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, OracleComp.support,
        OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨⟨a, s₁⟩, ⟨x, -, ha⟩, hrest⟩ := hmem
      obtain ⟨rfl, rfl⟩ := ha
      have hcont := ih _ _ hrest
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_query]
      exact ⟨_, Set.mem_univ _, hcont⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hmem
      obtain ⟨⟨r, s₁⟩, _, hrest⟩ := hmem
      have hcont := ih r s₁ hrest
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_query]
      exact ⟨r, Set.mem_univ _, hcont⟩

private theorem isQueryBounded_map {Q : Type} {sp : Q → Type} {α β : Type} {n : ℕ}
    {prog : ProbOracleComp sp α} (h : prog.IsQueryBounded n) (f : α → β) :
    (f <$> prog).IsQueryBounded n := by
  have h1 : (prog >>= fun a => pure (f a) : ProbOracleComp sp β).IsQueryBounded n :=
    (h.bind fun a => OracleComp.IsCostBounded.pure (f a) 0).mono (by omega : n + 0 ≤ n)
  simpa only [map_eq_pure_bind] using h1

private theorem isQueryBounded_aggMacChannelCore {K : Type} [DecidableEq K]
    {adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ p ∈ (adversary n aux).support, p.1.length ≤ L) :
    (aggMacChannelCore adversary n aux).IsQueryBounded (Q + L) := by
  have hlog : ∀ (req : K × List Bool) (s : List (K × List Bool)),
      (aggMacChannelLogHandler K n req s).IsQueryBounded 1 := by
    intro req s
    dsimp only [aggMacChannelLogHandler]
    split_ifs
    · have hq := isQueryBounded_map
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : K × List Bool => List Bool) req)
        (fun raw => (List.take n raw, req :: s))
      simpa only [Functor.map_map, Function.comp_def] using hq
    · exact (OracleComp.IsCostBounded.pure ([], s) 0).mono (by omega)
  have hphase1 : ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (aggMacChannelLogHandler K n))
      (adversary n aux)).run []).IsQueryBounded Q :=
    ProbOracleComp.IsCostBounded.run_interpret hlog hQ []
  refine OracleComp.IsCostBounded.bind_on_support hphase1 fun ⟨⟨batch, tag⟩, queried⟩ hmem => ?_
  have hblen : batch.length ≤ L := hL (batch, tag) (support_run_interpret_first _ _ [] hmem)
  dsimp only
  split_ifs
  · have hstep : ∀ e ∈ batch, (List.take n <$> ProbOracleComp.query
        (spec := fun _ : K × List Bool => List Bool) e).IsQueryBounded 1 := fun e _ =>
      isQueryBounded_map
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : K × List Bool => List Bool) e)
        (List.take n)
    have hmap := OracleComp.IsCostBounded.mapM hstep
    exact (hmap.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact (OracleComp.IsCostBounded.pure false L).mono (by omega)

/-- Query-count bound for `prfToAggMacDistinguisher`: `Q` signing queries plus at most `L`
verification queries for output batches of length `≤ L`. -/
theorem isQueryBounded_prfToAggMacDistinguisher {adversary : AggMacForger}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ p ∈ (adversary n aux).support, p.1.length ≤ L) :
    (prfToAggMacDistinguisher adversary n aux).IsQueryBounded (Q + L) := by
  have hQ' : (singleToChannelForger adversary n aux).IsQueryBounded Q :=
    isQueryBounded_map hQ (fun p => (p.1.map ((), ·), p.2))
  have hL' : ∀ p ∈ (singleToChannelForger adversary n aux).support, p.1.length ≤ L := by
    intro p hp
    simp only [singleToChannelForger, OracleComp.support, OracleComp.mem_supportWith_map_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa using hL q hq
  exact isQueryBounded_aggMacChannelCore hQ' hL'

/-- Query-count bound for `prfToAggMacMultiDistinguisher`: `Q` signing queries plus at most `L`
verification queries for output batches of length `≤ L`. -/
theorem isQueryBounded_prfToAggMacMultiDistinguisher {t : ℕ} {adversary : MultiAggMacForger t}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ p ∈ (adversary n aux).support, p.1.length ≤ L) :
    (prfToAggMacMultiDistinguisher t adversary n aux).IsQueryBounded (Q + L) :=
  isQueryBounded_aggMacChannelCore hQ hL

/-! ### Real-game reduction equalities -/

private theorem run_aggMacChannelLogHandler_eq {K α : Type} (n : ℕ)
    (oracle : K × List Bool → List Bool)
    (hlen : ∀ req, req.2.length = n → (oracle req).length = n)
    (prog : WordOracleComp K α) (queried : List (K × List Bool)) :
    ProbComp.eval (((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (aggMacChannelLogHandler K n))
      prog).run queried).run fun req => pure (oracle req)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun req q => if req.2.length == n then pure (oracle req, req :: q) else pure ([], q)))
      prog).run queried) := by
  induction prog using OracleComp.induction generalizing queried with
  | pure a => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
        ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x queried)
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [aggMacChannelLogHandler, StateT.run]
      by_cases h : req.2.length = n
      · have htake : List.take n (oracle req) = oracle req :=
          List.take_of_length_le (hlen req h).le
        simp only [beq_iff_eq.mpr h, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
          ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          PMF.pure_map, PMF.pure_bind, htake]
        exact ih (oracle req) (req :: queried)
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact ih [] queried

private theorem eval_run_mapM_query_take {K : Type} (oracle : K × List Bool → List Bool) (n : ℕ)
    (batch : List (K × List Bool)) (hbatch : ∀ e ∈ batch, e.2.length = n)
    (hlen : ∀ req, req.2.length = n → (oracle req).length = n) :
    ProbComp.eval ((batch.mapM fun e => List.take n <$>
      ProbOracleComp.query (spec := fun _ : K × List Bool => List Bool) e).run
        fun req => pure (oracle req)) =
      PMF.pure (batch.map oracle) := by
  induction batch with
  | nil => simp
  | cons e es ih =>
    have hes := ih fun x hx => hbatch x (List.mem_cons_of_mem e hx)
    have htake : List.take n (oracle e) = oracle e :=
      List.take_of_length_le (hlen e (hbatch e List.mem_cons_self)).le
    rw [List.mapM_cons, ProbOracleComp.run_bind, ProbComp.eval_bind]
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, htake]
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, hes, PMF.pure_bind]
    simp [ProbOracleComp.run_pure, ProbComp.eval_pure]

private theorem eval_aggMacChannelCore_real_eq {K : Type} [DecidableEq K]
    (oracle : K × List Bool → List Bool) (n : ℕ)
    (hlen : ∀ req, req.2.length = n → (oracle req).length = n)
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)) :
    ProbComp.eval ((aggMacChannelCore adversary n []).run fun req => pure (oracle req)) =
      ProbComp.eval (do
        let ((batch, tag), queried) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fun req q => if req.2.length == n then pure (oracle req, req :: q) else pure ([], q)))
          (adversary n [])).run []
        pure (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
          (aggMacCombineWord n (batch.map oracle) == tag) &&
          hasOddFreshEntry queried batch)) := by
  dsimp only [aggMacChannelCore]
  simp only [ProbOracleComp.run_bind, ProbComp.eval_bind]
  rw [run_aggMacChannelLogHandler_eq n oracle hlen]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨batch, tag⟩, queried⟩ => ?_)
  by_cases hcond : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
      hasOddFreshEntry queried batch) = true
  · simp only [hcond, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure]
    have hbatch : ∀ e ∈ batch, e.2.length = n := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1
    rw [eval_run_mapM_query_take oracle n batch hbatch hlen, PMF.pure_bind]
    simp only [Bool.and_eq_true] at hcond
    simp [hcond]
  · have hcond_f : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
        hasOddFreshEntry queried batch) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
    have hcond_false : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
        (aggMacCombineWord n (batch.map oracle) == tag) &&
        hasOddFreshEntry queried batch) = false := by
      simp only [Bool.and_eq_false_iff] at hcond_f ⊢
      rcases hcond_f with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inr h3
    simp [hcond_false]

private theorem hasOddFreshEntry_map_unit (queried batch : List (List Bool)) :
    hasOddFreshEntry (queried.map ((), ·)) (batch.map ((), ·)) =
      hasOddFreshEntry queried batch := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasOddFreshEntry_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hnot, hodd⟩
    refine ⟨e, he, fun hm => hnot ⟨e, hm, rfl⟩, ?_⟩
    rw [List.countP_map] at hodd
    simpa [Function.comp_def] using hodd
  · rintro ⟨e, he, hnot, hodd⟩
    refine ⟨((), e), ⟨e, he, rfl⟩, fun ⟨x, hx, hxe⟩ => hnot (by cases hxe; exact hx), ?_⟩
    rw [List.countP_map]
    simpa [Function.comp_def] using hodd

private theorem eval_interpret_singleToChannelForger
    (oracle : List Bool → List Bool) (n : ℕ)
    (prog : WordOracleComp Unit (List (List Bool) × List Bool)) (qs : List (List Bool)) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun req (q : List (Unit × List Bool)) =>
          if req.2.length == n then pure (oracle req.2, req :: q) else pure ([], q)))
      ((fun p => (p.1.map ((), ·), p.2)) <$> prog)).run (qs.map ((), ·))) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun req (q : List (List Bool)) =>
            if req.2.length == n then pure (oracle req.2, req.2 :: q) else pure ([], q)))
        prog).run qs)).map
          fun ((batch, tag), queried) =>
            ((batch.map ((), ·), tag), queried.map ((), ·)) := by
  induction prog using OracleComp.induction generalizing qs with
  | pure a => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    have hmap : (fun p : List (List Bool) × List Bool => (p.1.map ((), ·), p.2)) <$>
        (OracleComp.query q >>= cont) =
        OracleComp.query q >>= fun x =>
          (fun p : List (List Bool) × List Bool => (p.1.map ((), ·), p.2)) <$> cont x := by
      simp only [map_eq_pure_bind, bind_assoc]
    rw [hmap]
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x qs)
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [StateT.run]
      rcases req with ⟨⟨⟩, msg⟩
      by_cases hm : msg.length = n
      · simp only [beq_iff_eq.mpr hm, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind]
        have ih' := ih (oracle msg) (msg :: qs)
        simp only [List.map_cons] at ih'
        exact ih'
      · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        exact ih [] qs

/-- In `prfRealGame id family`, `prfToAggMacDistinguisher adversary` computes the exact
distribution of `aggMacEufCmaGame family adversary n` whenever `family` preserves bit lengths. -/
theorem eval_prfRealGame_prfToAggMacDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : AggMacForger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n) =
      ProbComp.eval (aggMacEufCmaGame family adversary n) := by
  simp only [prfRealGame, prfToAggMacDistinguisher, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, aggMacEufCmaGame]
  unfold aggMacSigningOracle
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hklen := BitString.length_of_mem_support_uniformList hkey
  have horacle : ∀ req : Unit × List Bool, req.2.length = n →
      (prfOracle family n key req.2).length = n := by
    intro req hreq
    simp only [prfOracle, hreq, ↓reduceIte]
    simpa only [hklen] using hlen key req.2 (hreq.trans hklen.symm)
  rw [eval_aggMacChannelCore_real_eq (fun req => prfOracle family n key req.2) n horacle]
  simp only [ProbComp.eval_bind]
  have hunit := eval_interpret_singleToChannelForger (prfOracle family n key) n (adversary n []) []
  simp only [List.map_nil] at hunit
  simp only [singleToChannelForger]
  rw [hunit, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rcases x with ⟨⟨batch, tag⟩, queried⟩
  dsimp only [Function.comp_apply]
  apply congrArg PMF.pure
  apply Bool.eq_iff_iff.mpr
  simp only [aggMacVerifyWord, hasOddFreshEntry_map_unit,
    List.all_map, List.map_map, Function.comp_def, Bool.and_eq_true]
  tauto

/-- In `prfMultiRealGame family t`, `prfToAggMacMultiDistinguisher t adversary` computes the exact
distribution of `aggMacMultiEufCmaGame family t adversary n` whenever `family` preserves bit
lengths. -/
theorem eval_prfMultiRealGame_prfToAggMacMultiDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n) =
      ProbComp.eval (aggMacMultiEufCmaGame family t adversary n) := by
  simp only [prfMultiRealGame, prfToAggMacMultiDistinguisher, ProbComp.eval_bind,
    BitString.eval_sampleList, aggMacMultiEufCmaGame]
  unfold aggMacMultiSigningOracle aggMacMultiTagWord
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hklen := BitString.length_of_mem_support_uniformList hkeys
  have horacle : ∀ req : Fin t × List Bool, req.2.length = n →
      (prfOracle family n (keyBlock n req.1 keys) req.2).length = n := by
    intro req hreq
    have hblen := length_keyBlock hklen req.1.isLt
    simp only [prfOracle, hreq, ↓reduceIte]
    simpa only [hblen] using hlen (keyBlock n req.1 keys) req.2 (hreq.trans hblen.symm)
  rw [eval_aggMacChannelCore_real_eq
    (fun req : Fin t × List Bool => prfOracle family n (keyBlock n req.1 keys) req.2) n horacle]
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rcases x with ⟨⟨batch, tag⟩, queried⟩
  apply congrArg PMF.pure
  apply Bool.eq_iff_iff.mpr
  simp only [aggMacMultiVerifyWord, Bool.and_eq_true]
  tauto

/-! ### Ideal random-function bound (`1 / 2 ^ n`) -/

private noncomputable def idealChannelGame {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (program : WordOracleComp K Bool) : ProbComp Bool := do
  let tables ← ProbComp.uniform (K → BitString n → BitString n)
  program.run fun request => pure (randomFunctionOracle n (tables request.1) request.2)

private noncomputable def idealPhase1Word {K : Type}
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)) (n : ℕ) :
    WordOracleComp K ((List (K × List Bool) × List Bool) × List (K × List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (aggMacChannelLogHandler K n))
    (adversary n [])).run []

private def idealChannelPost {K : Type} [DecidableEq K] (n : ℕ)
    (table : K × BitString n → BitString n)
    (out : (List (K × List Bool) × List Bool) × List (K × List Bool)) : Bool :=
  let ((batch, tag), queried) := out
  if batch.all (fun e => e.2.length == n) && (tag.length == n) &&
      hasOddFreshEntry queried batch then
    decide (aggVerify (fun u : Entry K (BitString n) => table (u.key, u.msg))
      (fun i : Fin batch.length => ⟨batch[i].1, BitString.ofList n batch[i].2⟩)
      (BitString.ofList n tag))
  else false

private theorem idealChannelPost_eq {K : Type} [DecidableEq K] (n : ℕ)
    (table : K × BitString n → BitString n)
    (out : (List (K × List Bool) × List Bool) × List (K × List Bool)) :
    (match out with
      | ((batch, tag), queried) =>
        batch.all (fun e => e.2.length == n) && (tag.length == n) &&
          (aggMacCombineWord n (batch.map fun e =>
            randomFunctionOracle n (fun m => table (e.1, m)) e.2) == tag) &&
          hasOddFreshEntry queried batch) =
      idealChannelPost n table out := by
  rcases out with ⟨⟨batch, tag⟩, queried⟩
  dsimp only [idealChannelPost]
  by_cases hcond : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
      hasOddFreshEntry queried batch) = true
  · simp only [hcond, ↓reduceIte]
    have hbatch : ∀ e ∈ batch, e.2.length = n := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1
    have htag : tag.length = n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1.2
    have hmap : batch.map (fun e => randomFunctionOracle n (fun m => table (e.1, m)) e.2) =
        List.ofFn fun i : Fin batch.length =>
          List.ofFn (table (batch[i].1, BitString.ofList n batch[i].2)) := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hi : i < batch.length := by simpa using hi₁
      have hm := hbatch batch[i] (List.getElem_mem hi)
      simp [randomFunctionOracle, hm]
    simp only [Bool.and_eq_true] at hcond
    rw [hmap, aggMacCombineWord_eq_ofFn_aggMac]
    simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.true_and, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h' := congrArg (BitString.ofList n) h
      rwa [BitString.ofList_ofFn] at h'
    · intro h
      rw [aggVerify] at h
      rw [h, BitString.ofFn_ofList htag]
  · have hcond_f : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
        hasOddFreshEntry queried batch) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_false_iff] at hcond_f ⊢
    rcases hcond_f with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inr h3

private theorem eval_idealChannelGame_bind_complete {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)) :
    let d : (K × BitString n) → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
    let c := OracleCodec.withOp K (OracleCodec.bitString n)
    ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) =
      (RandomOracle.complete d fun _ => none).bind fun table =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun q => PMF.pure (table q)) (c.adapt (idealPhase1Word adversary n))).map
            (idealChannelPost n table) := by
  intro d c
  have hunif : PMF.uniformOfFintype (K → BitString n → BitString n) =
      (RandomOracle.complete d fun _ => none).map Function.curry := by
    rw [RandomOracle.complete_empty, Probability.PMF.pi_uniformOfFintype]
    exact (Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.curry K (BitString n) (BitString n))).symm
  have hlen : ∀ table : K × BitString n → BitString n, ∀ req : K × List Bool,
      req.2.length = n → (randomFunctionOracle n (fun m => table (req.1, m)) req.2).length = n := by
    intro table req hreq
    simp [randomFunctionOracle, hreq]
  simp only [idealChannelGame, ProbComp.eval_bind, ProbComp.eval_uniform, hunif, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  unfold Function.curry
  dsimp only [Function.comp_apply]
  rw [eval_aggMacChannelCore_real_eq
    (fun req => randomFunctionOracle n (fun m => table (req.1, m)) req.2) n (hlen table)]
  have hrun : ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun req q => if req.2.length == n then
          (pure (randomFunctionOracle n (fun m => table (req.1, m)) req.2, req :: q) :
            ProbComp _)
          else (pure ([], q) : ProbComp _)))
      (adversary n [])).run []) =
      ProbComp.eval ((idealPhase1Word adversary n).run fun req =>
        pure (randomFunctionOracle n (fun m => table (req.1, m)) req.2)) :=
    (run_aggMacChannelLogHandler_eq n
      (fun req => randomFunctionOracle n (fun m => table (req.1, m)) req.2)
      (hlen table) (adversary n []) []).symm
  have hword : c.wordOracle (m := ProbComp) (fun q => pure (table q)) =
      fun req => pure (randomFunctionOracle n (fun m => table (req.1, m)) req.2) := by
    funext ⟨k, msg⟩
    rw [OracleCodec.wordOracle_withOp]
    by_cases hm : msg.length = n <;>
      simp [OracleCodec.wordOracle, OracleCodec.bitString, randomFunctionOracle, hm]
  rw [ProbComp.eval_bind, hrun]
  have hadapt := congrArg ProbComp.eval (c.run_adapt (idealPhase1Word adversary n)
    fun q => pure (table q))
  rw [hword] at hadapt
  rw [← hadapt, ← ProbOracleComp.interpret_pure_eq_eval_run]
  have hmap_pure : ∀ (m : PMF ((List (K × List Bool) × List Bool) × List (K × List Bool)))
      (f : _ → Bool), m.bind (fun a => PMF.pure (f a)) = m.map f := fun _ _ => rfl
  simp only [ProbComp.eval_pure, hmap_pure]
  exact congrArg (fun g => PMF.map g _) (funext fun out => idealChannelPost_eq n table out)

private theorem eval_idealChannelGame_eq_adapted {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)) :
    ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) =
      (do
        let (out, cache') ← ProbOracleComp.runWith
          (RandomOracle.answer fun _ : K × BitString n => PMF.uniformOfFintype (BitString n))
          ((OracleCodec.withOp K (OracleCodec.bitString n)).adapt
            (idealPhase1Word adversary n)) (fun _ => none)
        (RandomOracle.complete (fun _ : K × BitString n => PMF.uniformOfFintype (BitString n))
          cache').map (fun t => idealChannelPost n t out)) := by
  let d : (K × BitString n) → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let c := OracleCodec.withOp K (OracleCodec.bitString n)
  rw [eval_idealChannelGame_bind_complete n adversary]
  have hcomp := congrArg (fun p : PMF (((List (K × List Bool) × List Bool) ×
      List (K × List Bool)) × (K × BitString n → BitString n)) =>
      p.map fun z => idealChannelPost n z.2 z.1)
    (RandomOracle.run_interpret_answer_complete_prob d (c.adapt (idealPhase1Word adversary n))
      fun _ => none)
  simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hcomp.symm

private theorem answer_cache_mem_step {K : Type} [DecidableEq K] (n : ℕ)
    (d : K × BitString n → PMF (BitString n))
    (queried : List (K × List Bool))
    (cache c₁ : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (hinv : ∀ q : K × BitString n, (cache q).isSome → (q.1, List.ofFn q.2) ∈ queried)
    {req : K × List Bool} (hlen : req.2.length = n) {r : BitString n}
    (hc₁ : (r, c₁) ∈ (RandomOracle.answer d (req.1, BitString.ofList n req.2) cache).support) :
    ∀ q' : K × BitString n, (c₁ q').isSome → (q'.1, List.ofFn q'.2) ∈ req :: queried := by
  intro q' hq'
  by_cases hqq : q' = (req.1, BitString.ofList n req.2)
  · subst hqq
    simp [BitString.ofFn_ofList hlen]
  · have hcache : c₁ q' = cache q' := by
      dsimp only [RandomOracle.answer] at hc₁
      cases hcq : cache (req.1, BitString.ofList n req.2) with
      | none =>
        simp only [hcq, PMF.mem_support_map_iff] at hc₁
        obtain ⟨_, _, hce⟩ := hc₁
        obtain ⟨_, rfl⟩ := Prod.mk.inj hce
        exact Function.update_of_ne hqq _ _
      | some _ =>
        simp only [hcq, PMF.mem_support_pure_iff] at hc₁
        obtain ⟨_, rfl⟩ := Prod.mk.inj hc₁
        rfl
    rw [hcache] at hq'
    exact List.mem_cons_of_mem req (hinv q' hq')

private theorem runWith_answer_phase1_cache_mem {K α : Type} [DecidableEq K] (n : ℕ)
    (d : K × BitString n → PMF (BitString n))
    (prog : WordOracleComp K α) (queried : List (K × List Bool))
    (cache : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (hinv : ∀ q : K × BitString n, (cache q).isSome → (q.1, List.ofFn q.2) ∈ queried)
    {out : α × List (K × List Bool)}
    {cache' : RandomOracle.Cache (fun _ : K × BitString n => BitString n)}
    (hmem : (out, cache') ∈ (ProbOracleComp.runWith (RandomOracle.answer d)
      ((OracleCodec.withOp K (OracleCodec.bitString n)).adapt
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (aggMacChannelLogHandler K n))
          prog).run queried)) cache).support) :
    ∀ q : K × BitString n, (cache' q).isSome → (q.1, List.ofFn q.2) ∈ out.2 := by
  induction prog using OracleComp.induction generalizing queried cache with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleCodec.adapt_pure,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact hinv
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
        OracleCodec.adapt_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
        Function.comp_apply, PMF.mem_support_bind_iff] at hmem
      obtain ⟨x, -, hrest⟩ := hmem
      exact ih x queried cache hinv hrest
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind] at hmem
      dsimp only [aggMacChannelLogHandler, StateT.run] at hmem
      by_cases hlen : req.2.length = n
      · have hdec : (OracleCodec.bitString n).decodeQuery ((), req.2) =
            some (BitString.ofList n req.2) := by
          simp [OracleCodec.bitString, hlen]
        have hstep : (OracleCodec.withOp K (OracleCodec.bitString n)).adapt
            ((fun tag => (tag, req :: queried)) <$> (List.take n <$> ProbOracleComp.query req)) =
            (fun r : BitString n => (List.take n (List.ofFn r), req :: queried)) <$>
              ProbOracleComp.query (spec := fun _ : K × BitString n => BitString n)
                (req.1, BitString.ofList n req.2) := by
          rw [OracleCodec.adapt_map, OracleCodec.adapt_map, OracleCodec.adapt_query,
            OracleCodec.wordOracle_withOp]
          unfold OracleCodec.wordOracle
          rw [hdec]
          simp only [OracleCodec.bitString, Functor.map_map]
          rfl
        simp only [beq_iff_eq.mpr hlen, ↓reduceIte, OracleCodec.adapt_bind, hstep,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨_, _⟩, ⟨⟨r, c₁⟩, hc₁, hpair⟩, hrest⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ih (List.take n (List.ofFn r)) (req :: queried) c₁
          (answer_cache_mem_step n d queried cache c₁ hinv hlen hc₁) hrest
      · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte, OracleCodec.adapt_bind,
          OracleCodec.adapt_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
          PMF.pure_bind] at hmem
        exact ih [] queried cache hinv hmem

private theorem pi_update_map_update_term {Q : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q]
    [∀ q, Finite (R q)] (p : (q : Q) → PMF (R q)) (qStar : Q) (r0 v : R qStar)
    (t : (q : Q) → R q) (htv : t qStar = v) (b : (q : Q) → R q)
    [Decidable (t = Function.update b qStar v)] [Decidable (b = Function.update t qStar r0)] :
    (if t = Function.update b qStar v then
      Probability.PMF.pi (Function.update p qStar (PMF.pure r0)) b else 0) =
    if b = Function.update t qStar r0 then
      ∏ q ∈ Finset.univ.erase qStar, p q (t q) else 0 := by
  have : ∀ q, Fintype (R q) := fun q => Fintype.ofFinite (R q)
  by_cases hbe : b = Function.update t qStar r0
  · subst hbe
    have hte : t = Function.update (Function.update t qStar r0) qStar v := by
      funext q; by_cases hq : q = qStar
      · subst hq; simp [htv]
      · simp [Function.update_of_ne hq]
    simp only [← hte, ↓reduceIte]
    rw [Probability.PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ qStar)]
    simp only [Function.update_self, PMF.pure_apply, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hne := (Finset.mem_erase.mp hq).1
    simp [Function.update_of_ne hne]
  · by_cases hte : t = Function.update b qStar v
    · have hne0 : b qStar ≠ r0 := by
        intro hbr; apply hbe; funext q
        by_cases hq : q = qStar
        · subst hq; simp [hbr]
        · have hteq := congrFun hte q
          rw [Function.update_of_ne hq] at hteq ⊢
          exact hteq.symm
      have hpi : Probability.PMF.pi (Function.update p qStar (PMF.pure r0)) b = 0 := by
        rw [Probability.PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ qStar),
          Function.update_self, PMF.pure_apply]
        split_ifs with hrev
        · exact False.elim (hne0 hrev)
        · exact zero_mul _
      split_ifs
      exact hpi
    · split_ifs
      rfl

private theorem pi_update_map_update_eq {Q : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q]
    [∀ q, Finite (R q)] (p : (q : Q) → PMF (R q)) (qStar : Q) (r0 v : R qStar) :
    (Probability.PMF.pi (Function.update p qStar (PMF.pure r0))).map
        (Function.update · qStar v) =
      Probability.PMF.pi (Function.update p qStar (PMF.pure v)) := by
  classical
  have : ∀ q, Fintype (R q) := fun q => Fintype.ofFinite (R q)
  ext t
  rw [PMF.map_apply, Probability.PMF.pi_apply]
  by_cases htv : t qStar = v
  · trans (∑' b, if b = Function.update t qStar r0 then
        ∏ q ∈ Finset.univ.erase qStar, p q (t q) else 0)
    · convert tsum_congr (fun b => pi_update_map_update_term p qStar r0 v t htv b)
    rw [tsum_ite_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ qStar)]
    simp only [Function.update_self, PMF.pure_apply, htv, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hne := (Finset.mem_erase.mp hq).1
    simp [Function.update_of_ne hne]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ qStar)]
    simp only [Function.update_self, PMF.pure_apply, htv, ↓reduceIte, zero_mul]
    rw [tsum_eq_zero_iff]
    intro b
    split_ifs with hte
    · exact False.elim (htv (by simp [hte]))
    · rfl

private theorem complete_split_update {Q : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q]
    [∀ q, Finite (R q)] (d : (q : Q) → PMF (R q)) (cache : RandomOracle.Cache R) (qStar : Q)
    (hnone : cache qStar = none) (r0 : R qStar) :
    RandomOracle.complete d cache =
      (RandomOracle.complete d (Function.update cache qStar (some r0))).bind fun base =>
        (d qStar).map fun v => Function.update base qStar v := by
  have : ∀ q, Fintype (R q) := fun q => Fintype.ofFinite (R q)
  let p : (q : Q) → PMF (R q) := fun q => (cache q).elim (d q) PMF.pure
  have hpq : p qStar = d qStar := by simp [p, hnone]
  have hc0 : (fun q => ((Function.update cache qStar (some r0)) q).elim (d q) PMF.pure) =
      Function.update p qStar (PMF.pure r0) := by
    funext q
    by_cases hq : q = qStar
    · subst hq; simp
    · simp [p, Function.update_of_ne hq]
  dsimp only [RandomOracle.complete]
  rw [hc0]
  have hmap : ∀ {α β : Type} (f : α → β) (m : PMF α),
      m.map f = m.bind (fun a => PMF.pure (f a)) := fun _ _ => rfl
  simp only [hmap]
  rw [PMF.bind_comm, ← hpq]
  simp_rw [← hmap, pi_update_map_update_eq p qStar r0]
  exact (Probability.PMF.pi_bind_update p qStar).symm

private theorem aggVerify_at_point_prob {K : Type} [DecidableEq K] (n : ℕ)
    (base : K × BitString n → BitString n) (qStar : K × BitString n)
    {m : ℕ} (entries : Fin m → Entry K (BitString n)) (tag : BitString n)
    (hodd : entryCount entries ⟨qStar.1, qStar.2⟩ % 2 = 1) :
    ((PMF.uniformOfFintype (BitString n)).map fun v =>
      decide (aggVerify
        (fun u : Entry K (BitString n) => Function.update base qStar v (u.key, u.msg))
        entries tag)) true = (2 ^ n : ℝ≥0∞)⁻¹ := by
  have hcop : Nat.Coprime
      (entryCount entries ⟨qStar.1, qStar.2⟩) (Fintype.card (BitString n)) := by
    rw [BitString.card]
    refine Nat.Coprime.pow_right n ?_
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rw [Nat.dvd_iff_mod_eq_zero, hodd]; decide)).symm
  have heval : ∀ v : BitString n,
      (fun u : Entry K (BitString n) => Function.update base qStar v (u.key, u.msg)) =
        Function.update (fun u : Entry K (BitString n) => base (u.key, u.msg))
          ⟨qStar.1, qStar.2⟩ v := by
    intro v; funext u
    by_cases hu : u = ⟨qStar.1, qStar.2⟩
    · subst hu; simp
    · have hne : (u.key, u.msg) ≠ qStar := by
        intro h
        apply hu
        cases u
        rcases qStar with ⟨qk, qm⟩
        cases h
        rfl
      simp [Function.update_of_ne hne, Function.update_of_ne hu]
  have hprob := eval_aggVerify_update_uniform
    (fun u : Entry K (BitString n) => base (u.key, u.msg)) ⟨qStar.1, qStar.2⟩ entries tag hcop
  rw [show (2 ^ n : ℝ≥0∞) = ((2 ^ n : ℕ) : ℝ≥0∞) by norm_cast, ← BitString.card (n := n), ← hprob]
  simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun v => ?_
  by_cases hv : aggVerify (Function.update (fun u => base (u.key, u.msg)) ⟨qStar.1, qStar.2⟩ v)
      entries tag <;> simp [heval v, hv]

private theorem count_entry_eq_countP {K : Type} [DecidableEq K] (n : ℕ)
    {batch : List (K × List Bool)} (hbatch : ∀ e ∈ batch, e.2.length = n)
    {eStar : K × List Bool} (heLen : eStar.2.length = n) :
    entryCount (fun i : Fin batch.length => ⟨batch[i].1, BitString.ofList n batch[i].2⟩)
        ⟨eStar.1, BitString.ofList n eStar.2⟩ =
      batch.countP (fun x => decide (x = eStar)) := by
  rw [entryCount]
  conv_rhs =>
    rw [show batch = List.ofFn (fun i : Fin batch.length => batch[i]) from by simp,
      List.countP_ofFn]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  have hilen := hbatch batch[i] (List.getElem_mem i.isLt)
  have hiff : (⟨batch[i].1, BitString.ofList n batch[i].2⟩ : Entry K (BitString n)) =
      ⟨eStar.1, BitString.ofList n eStar.2⟩ ↔ batch[i] = eStar := by
    constructor
    · intro h
      have h1 : batch[i].1 = eStar.1 := congrArg Entry.key h
      have h2 : BitString.ofList n batch[i].2 = BitString.ofList n eStar.2 := congrArg Entry.msg h
      have h2' := congrArg List.ofFn h2
      simp only [BitString.ofFn_ofList hilen, BitString.ofFn_ofList heLen] at h2'
      exact Prod.ext h1 h2'
    · intro h; simp [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hiff]

private theorem idealPost_true_prob_le {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (cache' : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (out : (List (K × List Bool) × List Bool) × List (K × List Bool))
    (hinv : ∀ q : K × BitString n, (cache' q).isSome → (q.1, List.ofFn q.2) ∈ out.2) :
    ((RandomOracle.complete
      (fun _ : K × BitString n => PMF.uniformOfFintype (BitString n)) cache').map
        (fun t => idealChannelPost n t out)) true ≤ (2 ^ n : ℝ≥0∞)⁻¹ := by
  let d : K × BitString n → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  rcases out with ⟨⟨batch, tag⟩, queried⟩
  dsimp only [idealChannelPost]
  by_cases hcond : (batch.all (fun e => e.2.length == n) && (tag.length == n) &&
      hasOddFreshEntry queried batch) = true
  · simp only [hcond, ↓reduceIte]
    have hbatch : ∀ e ∈ batch, e.2.length = n := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond; exact hcond.1.1
    have hfresh : hasOddFreshEntry queried batch = true := by
      simp only [Bool.and_eq_true] at hcond; exact hcond.2
    obtain ⟨eStar, heMem, heNotQ, heOdd⟩ := (hasOddFreshEntry_iff queried batch).mp hfresh
    have heLen : eStar.2.length = n := hbatch eStar heMem
    let qStar : K × BitString n := (eStar.1, BitString.ofList n eStar.2)
    have hnone : cache' qStar = none := by
      cases hc : cache' qStar with
      | none => rfl
      | some _ =>
        have hmemq := hinv qStar (by simp [hc])
        have hof : (qStar.1, List.ofFn qStar.2) = eStar := by
          simp [qStar, BitString.ofFn_ofList heLen]
        exact False.elim (heNotQ (hof ▸ hmemq))
    have hcount : entryCount
        (fun i : Fin batch.length => ⟨batch[i].1, BitString.ofList n batch[i].2⟩)
        ⟨qStar.1, qStar.2⟩ % 2 = 1 := by
      rw [count_entry_eq_countP n hbatch heLen]; exact heOdd
    rw [complete_split_update d cache' qStar hnone 0, PMF.map_bind, PMF.bind_apply]
    have hconst : ∀ base : K × BitString n → BitString n,
        ((PMF.uniformOfFintype (BitString n)).map fun v =>
          decide (aggVerify (fun u => Function.update base qStar v (u.key, u.msg))
            (fun i : Fin batch.length => ⟨batch[i].1, BitString.ofList n batch[i].2⟩)
            (BitString.ofList n tag))) true = (2 ^ n : ℝ≥0∞)⁻¹ :=
      fun base => aggVerify_at_point_prob n base qStar _ _ hcount
    dsimp only [d]
    simp_rw [PMF.map_comp, Function.comp_def, hconst]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · simp [Bool.eq_false_iff.mpr hcond]

private theorem succProbability_idealChannelGame_le {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → WordOracleComp K (List (K × List Bool) × List Bool)) :
    Game.succProbability (ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n []))) ≤
      1 / 2 ^ n := by
  let d : K × BitString n → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let c := OracleCodec.withOp K (OracleCodec.bitString n)
  let p1 := ProbOracleComp.runWith (RandomOracle.answer d)
    (c.adapt (idealPhase1Word adversary n)) (fun _ => none)
  rw [eval_idealChannelGame_eq_adapted]
  have henn : (p1.bind fun z => (RandomOracle.complete d z.2).map
      (fun t => idealChannelPost n t z.1)) true ≤ (2 ^ n : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    calc ∑' z, p1 z * ((RandomOracle.complete d z.2).map (fun t => idealChannelPost n t z.1)) true
        ≤ ∑' z, p1 z * (2 ^ n : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun z => ?_
          by_cases hz : z ∈ p1.support
          · have hinv := runWith_answer_phase1_cache_mem n d (adversary n []) [] (fun _ => none)
              (fun q h => by simp at h) hz
            gcongr
            exact idealPost_true_prob_le n z.2 z.1 hinv
          · simp only [PMF.mem_support_iff, ne_eq, not_not] at hz
            simp [hz]
      _ = (2 ^ n : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc Game.succProbability _
      ≤ ((2 ^ n : ℝ≥0∞)⁻¹).toNNReal := ENNReal.toNNReal_mono (by simp) henn
    _ = 1 / 2 ^ n := by
        rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, show (2 : ℝ≥0∞).toNNReal = 2 from rfl,
          one_div]

/-- In `prfIdealGame id id`, `prfToAggMacDistinguisher adversary` outputs `true` with
probability at most `1 / 2 ^ n`. -/
theorem succProbability_prfIdealGame_prfToAggMacDistinguisher_le (adversary : AggMacForger)
    (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) ≤
      1 / 2 ^ n := by
  have heq : ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n) =
      ProbComp.eval
        (idealChannelGame n (aggMacChannelCore (singleToChannelForger adversary) n [])) := by
    simp only [prfIdealGame, prfToAggMacDistinguisher, idealChannelGame, id_eq, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    have hmap : PMF.uniformOfFintype (BitString n → BitString n) =
        (PMF.uniformOfFintype (Unit → BitString n → BitString n)).map (fun f => f ()) :=
      (Probability.PMF.uniformOfFintype_map_equiv
        (Equiv.funUnique Unit (BitString n → BitString n))).symm
    rw [hmap, PMF.bind_map]
    rfl
  rw [heq]
  exact succProbability_idealChannelGame_le n (singleToChannelForger adversary)

/-- In `prfMultiIdealGame t`, `prfToAggMacMultiDistinguisher t adversary` outputs `true` with
probability at most `1 / 2 ^ n`. -/
theorem succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le (t : ℕ)
    (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) ≤
      1 / 2 ^ n := by
  have heq : ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n) =
      ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) := by
    simp only [prfMultiIdealGame, prfToAggMacMultiDistinguisher, idealChannelGame,
      ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [heq]
  exact succProbability_idealChannelGame_le n adversary

/-! ### Main quantitative and asymptotic EUF-CMA security theorems -/

/-- Quantitative single-key adaptive aggregate-MAC bound: any forger's advantage in
`aggMacEufCmaGame` is at most the PRF distinguishing advantage of `prfToAggMacDistinguisher`
plus `1 / 2 ^ n`. -/
theorem succProbability_aggMacEufCmaGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : AggMacForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        1 / 2 ^ n := by
  rw [← eval_prfRealGame_prfToAggMacDistinguisher hlen adversary n]
  calc Game.succProbability
        (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
      = Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (PMF.pure false) := (Game.advantage_pure_false _).symm
    _ ≤ Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        Game.advantage
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        1 / 2 ^ n := by
          rw [Game.advantage_pure_false]
          exact add_le_add_right
            (succProbability_prfIdealGame_prfToAggMacDistinguisher_le adversary n) _

/-- Any length-preserving `PseudorandomFunction` yields an adaptively unforgeable single-key
word-level Katz–Lindell aggregate MAC (`AggMacEUFCMA`). -/
theorem PseudorandomFunction.aggMacEufCma {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family) : AggMacEUFCMA family := by
  intro adversary hadv
  have hprf := hfamily.secure (prfToAggMacDistinguisher adversary)
    (isOraclePPT_prfToAggMacDistinguisher hadv)
  exact negligible_of_le (hprf.add negligible_one_div_two_pow)
    (succProbability_aggMacEufCmaGame_le hfamily.length_eq adversary)

/-- Quantitative `t`-sender multi-key adaptive aggregate-MAC bound: any forger's success
probability in `aggMacMultiEufCmaGame` is at most the `t`-hybrid PRF distinguishing bound plus
`1 / 2 ^ n`. -/
theorem succProbability_aggMacMultiEufCmaGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)) ≤
      (∑ j ∈ Finset.range t,
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (prfMultiReduction family t j (prfToAggMacMultiDistinguisher t adversary)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction family t j (prfToAggMacMultiDistinguisher t adversary)) n))) +
        1 / 2 ^ n := by
  rw [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hlen t adversary n]
  calc Game.succProbability
        (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
      = Game.advantage
          (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
          (PMF.pure false) := (Game.advantage_pure_false _).symm
    _ ≤ Game.advantage
          (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) +
        Game.advantage
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ (∑ j ∈ Finset.range t, _) + 1 / 2 ^ n := by
          rw [Game.advantage_pure_false]
          exact add_le_add
            (advantage_prfMultiRealGame_prfMultiIdealGame_le hlen
              (prfToAggMacMultiDistinguisher t adversary) n)
            (succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n)

/-- Any length-preserving `PseudorandomFunction` yields an adaptively unforgeable `t`-sender
multi-key word-level Katz–Lindell aggregate MAC (`AggMacMultiEUFCMA`) for every fixed constant
sender count `t : ℕ`. -/
theorem PseudorandomFunction.aggMacMultiEufCma {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family) (t : ℕ) : AggMacMultiEUFCMA family t := by
  intro adversary hadv
  have hmulti := hfamily.multiKey_constantCount t (prfToAggMacMultiDistinguisher t adversary)
    (isOraclePPT_prfToAggMacMultiDistinguisher hadv)
  refine negligible_of_le (hmulti.add negligible_one_div_two_pow) fun n => ?_
  rw [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hfamily.length_eq t adversary n,
    ← Game.advantage_pure_false
      (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))]
  calc Game.advantage
        (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
        (PMF.pure false)
      ≤ Game.advantage
          (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) +
        Game.advantage
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ _ := by
          rw [Game.advantage_pure_false]
          dsimp only [Pi.add_apply]
          gcongr
          exact succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n

/-! ### Structural boundaries and non-vacuity -/

/-- Even without any oracle queries, duplicating an arbitrary message `[msg, msg]` with the zero
tag passes `aggMacVerifyWord` with probability `1`, whereas `hasOddFreshEntry [] [msg, msg]`
rejects it (`= false`). -/
theorem aggMac_dup_forgery_succProbability (family : List Bool → List Bool → List Bool)
    {n : ℕ} {msg : List Bool} (hmsg : msg.length = n)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    hasOddFreshEntry [] [msg, msg] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle family n key))
          (pure ([msg, msg], List.replicate msg.length false))).run []
        pure (aggMacVerifyWord family n key batch tag))) = 1 := by
  refine ⟨by simp [hasOddFreshEntry], ?_⟩
  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, BitString.eval_sampleList]
  have h1 : ∀ key ∈ (BitString.uniformList n).support,
      aggMacVerifyWord family n key [msg, msg] (List.replicate msg.length false) = true := by
    intro key hkey
    have hklen := BitString.length_of_mem_support_uniformList hkey
    have hfl : (aggMacTagWord family n key msg).length = n := by
      simp only [aggMacTagWord, prfOracle, hmsg, ↓reduceIte]
      simpa only [hklen] using hlen key msg (hmsg.trans hklen.symm)
    have hpair := Cslib.BitString.listXor_pair n
      (aggMacTagWord family n key msg) (aggMacTagWord family n key msg)
    have hzero : aggMacCombineWord n
        [aggMacTagWord family n key msg, aggMacTagWord family n key msg] =
        List.replicate n false := by
      rw [aggMacCombineWord, hpair, BitString.add_self]
      exact List.ext_getElem (by simp) fun _ _ _ => by
        simp only [List.getElem_ofFn, Pi.zero_apply, List.getElem_replicate]
        rfl
    simp [aggMacVerifyWord, hmsg, hzero]
  have hconst : ((BitString.uniformList n).bind fun key =>
      PMF.pure (aggMacVerifyWord family n key [msg, msg] (List.replicate msg.length false))) =
      PMF.pure true :=
    (PMF.bind_congr_on_support _ _ _ fun key hkey => congrArg PMF.pure (h1 key hkey)).trans
      (PMF.bind_const _ _)
  rw [hconst]
  simp [Game.succProbability]

private theorem verify_cancel_middle (family : List Bool → List Bool → List Bool)
    {n : ℕ} {key m₁ m₂ : List Bool} (hklen : key.length = n)
    (hm₁ : m₁.length = n) (hm₂ : m₂.length = n)
    (hlen : ∀ k q, q.length = k.length → (family k q).length = k.length) :
    aggMacVerifyWord family n key [m₁, m₂, m₂] (aggMacTagWord family n key m₁) = true := by
  have hfl₁ : (aggMacTagWord family n key m₁).length = n := by
    simp only [aggMacTagWord, prfOracle, hm₁, ↓reduceIte]
    simpa only [hklen] using hlen key m₁ (hm₁.trans hklen.symm)
  have hfl₂ : (aggMacTagWord family n key m₂).length = n := by
    simp only [aggMacTagWord, prfOracle, hm₂, ↓reduceIte]
    simpa only [hklen] using hlen key m₂ (hm₂.trans hklen.symm)
  have hentries : [aggMacTagWord family n key m₁, aggMacTagWord family n key m₂,
      aggMacTagWord family n key m₂] =
      List.ofFn fun i : Fin 3 =>
        List.ofFn (BitString.ofList n (aggMacTagWord family n key ([m₁, m₂, m₂][i]))) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    rcases i with _ | _ | _ | i <;> simp [BitString.ofFn_ofList hfl₁, BitString.ofFn_ofList hfl₂]
  have hxor : aggMacCombineWord n [aggMacTagWord family n key m₁,
      aggMacTagWord family n key m₂, aggMacTagWord family n key m₂] =
      aggMacTagWord family n key m₁ := by
    rw [hentries, aggMacCombineWord, Cslib.BitString.listXor_eq_ofFn_sum, Fin.sum_univ_three]
    simp only [BitString.ofList_ofFn]
    change List.ofFn
      (BitString.ofList n (aggMacTagWord family n key m₁) +
        BitString.ofList n (aggMacTagWord family n key m₂) +
        BitString.ofList n (aggMacTagWord family n key m₂)) =
      aggMacTagWord family n key m₁
    rw [add_assoc, BitString.add_self, add_zero, BitString.ofFn_ofList hfl₁]
  simp [aggMacVerifyWord, hm₁, hm₂, hfl₁, hxor]

/-- Querying `m₁` alone and outputting `[m₁, m₂, m₂]` with `m₁`'s tag passes `aggMacVerifyWord`
with probability `1`, even though `m₂` was never queried (`m₂ ∉ [m₁]`); `hasOddFreshEntry` rejects
because `m₂` has even multiplicity `2`. -/
theorem aggMac_xor_cancel_forgery (family : List Bool → List Bool → List Bool)
    {n : ℕ} {m₁ m₂ : List Bool} (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) (hne : m₂ ≠ m₁)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    hasOddFreshEntry [m₁] [m₁, m₂, m₂] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle family n key))
          (do let t₁ ← ProbOracleComp.query ((), m₁); pure ([m₁, m₂, m₂], t₁))).run []
        pure (aggMacVerifyWord family n key batch tag))) = 1 := by
  refine ⟨by simp [hasOddFreshEntry, hne, hne.symm], ?_⟩
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, aggMacSigningOracle]
  simp only [beq_iff_eq.mpr hm₁, ↓reduceIte, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  have hconst : ((BitString.uniformList n).bind fun key =>
      PMF.pure (aggMacVerifyWord family n key [m₁, m₂, m₂] (aggMacTagWord family n key m₁))) =
      PMF.pure true :=
    (PMF.bind_congr_on_support _ _ _ fun key hkey => congrArg PMF.pure
      (verify_cancel_middle family (BitString.length_of_mem_support_uniformList hkey)
        hm₁ hm₂ hlen)).trans (PMF.bind_const _ _)
  rw [hconst]
  simp [Game.succProbability]

/-- Querying `m₁` and `m₂` individually lets any forger assemble a valid aggregate MAC for the
previously unsubmitted batch `[m₁, m₂]` with probability `1`; hence requiring an unqueried entry
(`hasOddFreshEntry`) is essential. -/
theorem aggMac_subset_xor_forgery (family : List Bool → List Bool → List Bool)
    {n : ℕ} {m₁ m₂ : List Bool} (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) :
    hasOddFreshEntry [m₂, m₁] [m₁, m₂] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle family n key))
          (do
            let t₁ ← ProbOracleComp.query ((), m₁)
            let t₂ ← ProbOracleComp.query ((), m₂)
            pure ([m₁, m₂], aggMacCombineWord n [t₁, t₂]))).run []
        pure (aggMacVerifyWord family n key batch tag))) = 1 := by
  refine ⟨by simp [hasOddFreshEntry], ?_⟩
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, aggMacSigningOracle]
  simp only [beq_iff_eq.mpr hm₁, beq_iff_eq.mpr hm₂, ↓reduceIte, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  have h1 : ∀ key : List Bool,
      aggMacVerifyWord family n key [m₁, m₂]
        (aggMacCombineWord n [aggMacTagWord family n key m₁, aggMacTagWord family n key m₂]) =
        true := fun key => aggMacVerifyWord_combine_tags (batch := [m₁, m₂])
    (fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption) rfl
  simp_rw [h1, PMF.bind_const]
  simp [Game.succProbability]

/-- At tag width `n = 0`, the trivial 0-query forgery `([[]], [])` succeeds with probability `1`,
matching the `1 / 2 ^ 0 = 1` ideal bound. -/
theorem aggMac_zero_width_boundary (family : List Bool → List Bool → List Bool) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family
      (fun _ _ => pure ([[]], [])) 0)) = 1 := by
  simp only [aggMacEufCmaGame, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList,
    BitString.uniformList_zero]
  have hverify : aggMacVerifyWord family 0 [] [[]] [] = true := by
    simp [aggMacVerifyWord, aggMacCombineWord, Cslib.BitString.listXor]
  have hfresh : hasOddFreshEntry ([] : List (List Bool)) [[]] = true := by decide
  simp [hverify, hfresh, Game.succProbability]

private theorem aggMacCombineWord_singleton_zero (n : ℕ) :
    aggMacCombineWord n [List.replicate n false] = List.replicate n false := by
  have heq : [List.replicate n false] =
      List.ofFn (fun _ : Fin 1 => List.ofFn (0 : BitString n)) := by
    have hz : List.ofFn (0 : BitString n) = List.replicate n false :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [show (0 : Bool) = false from rfl]
    simp [hz]
  rw [aggMacCombineWord, heq, Cslib.BitString.listXor_eq_ofFn_sum]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [show (0 : Bool) = false from rfl]

/-- Non-vacuity of the `PseudorandomFunction` hypothesis in single-key `AggMacEUFCMA`: the
polynomial-time, length-preserving constant-zero family violates `AggMacEUFCMA`. -/
theorem not_aggMacEufCma_constZero :
    ComputableInPolyTime (fun p : List Bool × List Bool => List.replicate p.1.length false)
        (encProd encBits encBits) encBits ∧
      (∀ key query : List Bool, query.length = key.length →
        (List.replicate key.length false).length = key.length) ∧
      ¬ AggMacEUFCMA (fun key _ => List.replicate key.length false) := by
  have hpoly : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.replicate p.1.length false)
      (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (by fun_prop)
  refine ⟨hpoly, fun key _ _ => List.length_replicate, fun heuf => ?_⟩
  let adv : AggMacForger := fun n _ => pure ([List.replicate n false], List.replicate n false)
  have hadv : IsOraclePPT encAggForgery adv := by
    apply ComputableInPolyTime.isOraclePPTOn
    have hword : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
        (encProd encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (.fst _ _)
    exact ((ComputableInPolyTime.cons encBits).comp
      (hword.prod (ComputableInPolyTime.const []))).prod hword
  have hwin : ∀ n, Game.succProbability
      (ProbComp.eval (aggMacEufCmaGame (fun key _ => List.replicate key.length false) adv n)) =
      1 := by
    intro n
    simp only [aggMacEufCmaGame, adv, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have h1 : ∀ key ∈ (BitString.uniformList n).support,
        aggMacVerifyWord (fun key _ => List.replicate key.length false) n key
          [List.replicate n false] (List.replicate n false) &&
          hasOddFreshEntry [] [List.replicate n false] = true := by
      intro key hkey
      have hklen := BitString.length_of_mem_support_uniformList hkey
      have hxor : aggMacCombineWord n
          [aggMacTagWord (fun key _ => List.replicate key.length false) n key
            (List.replicate n false)] = List.replicate n false := by
        simpa only [aggMacTagWord, prfOracle, List.length_replicate, ↓reduceIte, hklen] using
          aggMacCombineWord_singleton_zero n
      have hfresh : hasOddFreshEntry [] [List.replicate n false] = true := by
        simp [hasOddFreshEntry]
      simp [aggMacVerifyWord, hxor, hfresh]
    have hconst : ((BitString.uniformList n).bind fun key =>
        PMF.pure (aggMacVerifyWord (fun key _ => List.replicate key.length false) n key
          [List.replicate n false] (List.replicate n false) &&
          hasOddFreshEntry [] [List.replicate n false])) = PMF.pure true :=
      (PMF.bind_congr_on_support _ _ _ fun key hkey => congrArg PMF.pure (h1 key hkey)).trans
        (PMF.bind_const _ _)
    rw [hconst]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (by simpa [hwin] using heuf adv hadv)

/-- Non-vacuity of the `PseudorandomFunction` hypothesis in multi-key `AggMacMultiEUFCMA 1`: the
polynomial-time, length-preserving constant-zero family violates `AggMacMultiEUFCMA 1`. -/
theorem not_aggMacMultiEufCma_constZero :
    ¬ AggMacMultiEUFCMA (fun key _ => List.replicate key.length false) 1 := by
  intro heuf
  let adv : MultiAggMacForger 1 :=
    fun n _ => pure ([(0, List.replicate n false)], List.replicate n false)
  have hadv : IsOraclePPT (encMultiAggForgery 1) adv := by
    apply ComputableInPolyTime.isOraclePPTOn
    have hword : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
        (encProd encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (.fst _ _)
    have hentry : ComputableInPolyTime (fun p : ℕ × List Bool => (0, List.replicate p.1 false))
        (encProd encUnary encBits) (encMultiAggEntry 1) :=
      (ComputableInPolyTime.const (encOut := encFinEnum (Fin 1)) (0 : Fin 1)).prod hword
    exact ((ComputableInPolyTime.cons (encMultiAggEntry 1)).comp
      (hentry.prod (ComputableInPolyTime.const []))).prod hword
  have hwin : ∀ n, Game.succProbability
      (ProbComp.eval (aggMacMultiEufCmaGame (fun key _ => List.replicate key.length false) 1
        adv n)) = 1 := by
    intro n
    simp only [aggMacMultiEufCmaGame, adv, OracleComp.interpret_pure,
      StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      BitString.eval_sampleList, one_mul]
    have h1 : ∀ keys ∈ (BitString.uniformList n).support,
        aggMacMultiVerifyWord (fun key _ => List.replicate key.length false) n keys
          [((0 : Fin 1), List.replicate n false)] (List.replicate n false) &&
          hasOddFreshEntry [] [((0 : Fin 1), List.replicate n false)] = true := by
      intro keys hkeys
      have hklen := BitString.length_of_mem_support_uniformList hkeys
      have hkl : (keyBlock n (0 : Fin 1) keys).length = n :=
        length_keyBlock (t := 1) (by omega) (by decide)
      have hxor : aggMacCombineWord n
          [aggMacMultiTagWord (fun key _ => List.replicate key.length false) n keys
            ((0 : Fin 1), List.replicate n false)] = List.replicate n false := by
        simpa only [aggMacMultiTagWord, aggMacTagWord, prfOracle, List.length_replicate, ↓reduceIte,
          hkl] using aggMacCombineWord_singleton_zero n
      have hfresh : hasOddFreshEntry [] [((0 : Fin 1), List.replicate n false)] = true := by
        simp [hasOddFreshEntry]
      simp [aggMacMultiVerifyWord, hxor, hfresh]
    have hconst : ((BitString.uniformList n).bind fun keys =>
        PMF.pure (aggMacMultiVerifyWord (fun key _ => List.replicate key.length false) n keys
          [((0 : Fin 1), List.replicate n false)] (List.replicate n false) &&
          hasOddFreshEntry [] [((0 : Fin 1), List.replicate n false)])) = PMF.pure true :=
      (PMF.bind_congr_on_support _ _ _ fun keys hkeys => congrArg PMF.pure (h1 keys hkeys)).trans
        (PMF.bind_const _ _)
    rw [hconst]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (by simpa [hwin] using heuf adv hadv)

end Cslib.Crypto.AggregateMAC
