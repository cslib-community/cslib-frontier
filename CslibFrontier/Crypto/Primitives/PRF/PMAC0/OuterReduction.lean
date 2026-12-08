/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Message
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Tactic.RealizePPT

/-!
# The PMAC0 outer PRF reduction

After the inner switch for [BonehShoup2023], v0.6, §6.11, Figure 6.9, a uniform
table on position-tagged blocks supplies the XOR digest. Sample the table on demand
and share its entries across the adversary's requests. Valid messages
forward one digest to the outer oracle, while malformed messages carry no query.

## Main definitions

* `Cslib.Crypto.PRF.pmac0OuterReduction`: the outer-oracle distinguisher.

## Main results

* `Cslib.Crypto.PRF.run_pmac0OuterReduction`: a shared lazy inner table and capped outer replies.
* `Cslib.Crypto.PRF.isQueryBounded_pmac0OuterReduction`: at most one outer call per request.
* `Cslib.Crypto.PRF.isOraclePPT_pmac0OuterReduction`: strict oracle PPT with unary width schedules.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM

private abbrev pmac0TagCacheEncoding : List (List Bool × List Bool) ↪ List Bool :=
  encMemoCache encBits encBits

private noncomputable def pmac0TagStep (digestWidth : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  memoize (fun _ => BitString.sampleList digestWidth) req.2

private noncomputable def pmac0SampledDigest (ℓ width digestWidth : ℕ) (word : List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  (pmac0DigestQueries ℓ width digestWidth word).runState (pmac0TagStep digestWidth)

private noncomputable def pmac0OuterHandler (p ℓ width digestWidth outWidth : ℕ)
    (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (WordOracleComp Unit) (List Bool) :=
  fun cache =>
    if pmac0MessageWordValid p ℓ width req.2 then do
      let (digest, cache') ← ProbOracleComp.sample
        ((pmac0SampledDigest ℓ width digestWidth req.2).run cache)
      (fun reply => (reply, cache')) <$>
        ((·.take outWidth) <$> ProbOracleComp.query ((), digest))
    else
      pure ([], cache)

/-- Simulate the PMAC0 word interface against the outer challenger, sampling inner
tagged replies lazily in one private cache. Valid messages send one digest and the
reply is capped at `outWidth n`. Invalid messages return `[]`. -/
noncomputable def pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (pmac0OuterHandler (p n) (ℓ n) (width n) (digestWidth n) (outWidth n))) (A n aux)).run []

/-- Run the outer reduction against an oracle on digest words. The adversary's valid
messages share one lazy table of uniform tagged replies. A valid message sends its
digest to `outer` and receives the capped reply. An invalid message returns the empty
word without a call or a table update. -/
theorem run_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (outer : List Bool → ProbComp (List Bool)) :
    (pmac0OuterReduction p ℓ width digestWidth outWidth A n aux).run
        (fun q => outer q.2) =
      Prod.fst <$> ((A n aux).runState fun request =>
        if pmac0MessageWordValid (p n) (ℓ n) (width n) request.2 then do
          let digest ← (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState
            (fun q => memoize (fun _ => BitString.sampleList (digestWidth n)) q.2)
          StateT.lift (List.take (outWidth n) <$> outer digest)
        else pure []).run [] := by
  let oracle : Unit × List Bool → ProbComp (List Bool) := fun q => outer q.2
  have hrun : IsMonadHom (WordOracleComp Unit) ProbComp (fun {_} program => program.run oracle) :=
    .mk' (fun a => ProbOracleComp.run_pure a oracle)
      (fun program next => ProbOracleComp.run_bind program next oracle)
  simp only [pmac0OuterReduction, ProbOracleComp.run_map]
  apply congrArg (Functor.map Prod.fst)
  rw [OracleComp.map_run_interpret hrun, ProbOracleComp.runState]
  congr 2 with q cache
  cases q with
  | inl k =>
    simp [OracleComp.sumHandler, StateT.lift]
  | inr request =>
    simp only [OracleComp.sumHandler, pmac0OuterHandler]
    split_ifs
    · change _ = (do
        let digest ← pmac0SampledDigest (ℓ n) (width n) (digestWidth n) request.2
        StateT.lift (List.take (outWidth n) <$> outer digest)).run cache
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
        ProbOracleComp.run_query, StateT.run_bind, StateT.run_lift]
      simp [oracle, bind_pure_comp]
    · rfl

private theorem pmac0TagStep_growth {digestWidth : ℕ} {req : Unit × List Bool}
    {cache : List (List Bool × List Bool)} {result : List Bool × List (List Bool × List Bool)}
    (hresult : result ∈ (ProbComp.eval ((pmac0TagStep digestWidth req).run cache)).support) :
    (pmac0TagCacheEncoding result.2).length ≤
      (pmac0TagCacheEncoding cache).length + (4 * req.2.length + 2 * digestWidth + 3) := by
  change result ∈ (ProbComp.eval
    (memoize (fun _ => BitString.sampleList digestWidth) req.2 cache)).support at hresult
  rw [ProbComp.eval_memoize] at hresult
  have hvalues : ∀ value ∈ (ProbComp.eval (BitString.sampleList digestWidth)).support,
      (encBits value).length ≤ digestWidth := by
    intro value hvalue
    rw [encBits_apply]
    rw [BitString.eval_sampleList] at hvalue
    exact (BitString.length_of_mem_support_uniformList hvalue).le
  have hgrowth := memoize_cache_growth_le encBits encBits _ req.2 cache digestWidth
    hvalues result hresult
  simpa only [encBits_apply, Nat.add_assoc] using hgrowth

private theorem isPPTOn_pmac0SampledDigest {ℓ width digestWidth : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary encBits) pmac0TagCacheEncoding)
      (encProd encBits pmac0TagCacheEncoding) (fun x =>
        (pmac0SampledDigest (ℓ x.1.1) (width x.1.1) (digestWidth x.1.1) x.1.2).run x.2) := by
  let messageEncoding := encProd encUnary encBits
  let input := encProd messageEncoding pmac0TagCacheEncoding
  let callEncoding := encHandlerCall input (encFinEnum Unit) pmac0TagCacheEncoding
  let requestState := encProd (encProd (encFinEnum Unit) encBits) pmac0TagCacheEncoding
  have hcaller := ComputableInPolyTime.fst input requestState
  have hstate := ComputableInPolyTime.snd input requestState
  have hstep : IsPPTOn callEncoding (encProd encBits pmac0TagCacheEncoding)
      (fun x => (pmac0TagStep (digestWidth x.1.1.1) x.2.1).run x.2.2) :=
    IsPPTOn.memoize (input := callEncoding) (keyEncoding := encBits) (valueEncoding := encBits)
      (compute := fun x _ => BitString.sampleList (digestWidth x.1.1.1))
      (query := fun x => x.2.1.2) (hdigest.comp hcaller.fst'.fst').sampleList
      hstate.fst'.snd' hstate.snd'
  unfold pmac0SampledDigest ProbOracleComp.runState
  refine (isOraclePPTOn_pmac0DigestQueries hℓ hwidth hdigest)
    |>.run_interpret_preprocess_of_bounded_growth (operationEncoding := encFinEnum Unit)
      (prepare := Prod.fst) (growth := fun x word => 4 * word.length + 2 * digestWidth x.1.1 + 3)
      (ComputableInPolyTime.fst messageEncoding pmac0TagCacheEncoding) hstep
      (ComputableInPolyTime.snd messageEncoding pmac0TagCacheEncoding)
      (fun _ _ => True) (fun _ => trivial) ?_ ?_
  · have hwidthBound : PolyBounded
        (fun x => (encProd input encBits x).length) (fun x => digestWidth x.1.1.1) :=
      (hdigest.comp (ComputableInPolyTime.fst input encBits).fst'.fst').polyBounded
    growth_poly
  · intro x req cache _ result hresult
    exact ⟨trivial, pmac0TagStep_growth hresult⟩

private theorem pmac0SampledDigest_growth {ℓ width digestWidth : ℕ} {word : List Bool}
    {cache : List (List Bool × List Bool)} {result : List Bool × List (List Bool × List Bool)}
    (hresult : result ∈
      (ProbComp.eval ((pmac0SampledDigest ℓ width digestWidth word).run cache)).support) :
    (pmac0TagCacheEncoding result.2).length ≤ (pmac0TagCacheEncoding cache).length +
      ℓ * (4 * (ℓ + width) + 2 * digestWidth + 3) := by
  let cost (req : Unit × List Bool) := 4 * req.2.length + 2 * digestWidth + 3
  have hqueries : (pmac0DigestQueries ℓ width digestWidth word).IsQueryBounded ℓ :=
    UHF.isQueryBounded_xorHashWordQueries _ _ _
  have hcost := hqueries.mul_of_le_of_queriesSatisfy
    (c := 4 * (ℓ + width) + 2 * digestWidth + 3) (cost' := Sum.elim (fun _ => 0) cost)
    (queriesSatisfy_pmac0DigestQueries_length ℓ width digestWidth word) (by
      rintro (k | q) hq
      · simp
      · change q.2.length = ℓ + width at hq
        simp [cost, hq])
  exact ProbOracleComp.measure_runState_le hcost (pmac0TagStep digestWidth)
    (fun s => (pmac0TagCacheEncoding s).length) (fun _ _ _ hz => pmac0TagStep_growth hz)
    cache result hresult

private theorem isOraclePPTOn_pmac0OuterHandler {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum Unit) pmac0TagCacheEncoding)
      (encProd encBits pmac0TagCacheEncoding) (fun x =>
        (pmac0OuterHandler (p x.1.1) (ℓ x.1.1) (width x.1.1)
          (digestWidth x.1.1) (outWidth x.1.1) x.2.1).run x.2.2) := by
  have hvalid := computableInPolyTime_pmac0MessageWordValid hp hℓ hwidth
  have hsample := isPPTOn_pmac0SampledDigest hℓ hwidth hdigest
  realize_ppt [pmac0OuterHandler, StateT.run, encHandlerCall, pmac0TagCacheEncoding]

private theorem pmac0OuterHandler_resources {p ℓ width digestWidth outWidth : ℕ}
    {req : Unit × List Bool} {cache : List (List Bool × List Bool)}
    {result : List Bool × List (List Bool × List Bool)}
    (hresult : result ∈ OracleComp.support ((pmac0OuterHandler p ℓ width digestWidth outWidth
      req).run cache)) :
    result.1.length ≤ outWidth ∧ (pmac0TagCacheEncoding result.2).length ≤
      (pmac0TagCacheEncoding cache).length + ℓ * (4 * (ℓ + width) + 2 * digestWidth + 3) := by
  simp only [pmac0OuterHandler, StateT.run] at hresult
  split at hresult
  · obtain ⟨⟨digest, cache'⟩, hsample, hcont⟩ :=
      OracleComp.mem_supportWith_bind_iff.mp hresult
    change (digest, cache') ∈ OracleComp.support
      (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
        ((pmac0SampledDigest ℓ width digestWidth req.2).run cache)) at hsample
    rw [ProbOracleComp.support_sample] at hsample
    have hgrowth := pmac0SampledDigest_growth hsample
    simp only [Functor.map_map] at hcont
    obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hcont
    exact ⟨List.length_take_le _ _, hgrowth⟩
  · rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩

/-- The outer reduction is uniform strict oracle PPT with a binary modulus schedule and
unary block cap, block width, digest width and reply cap. Each simulated message adds at most
one cache entry per block and reads only the declared prefix of the outer reply. -/
theorem isOraclePPT_pmac0OuterReduction {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (pmac0OuterReduction p ℓ width digestWidth outWidth A) := by
  have hrun := hA.on.run_interpret_preprocess_open (operationEncoding := encFinEnum Unit)
    (handler := fun x req cache => (pmac0OuterHandler (p x.1) (ℓ x.1) (width x.1)
      (digestWidth x.1) (outWidth x.1) req).run cache)
    (prepare := id) (resources := fun x _ =>
      ℓ x.1 * (4 * (ℓ x.1 + width x.1) + 2 * digestWidth x.1 + 3) + outWidth x.1)
    ComputableInPolyTime.id' (isOraclePPTOn_pmac0OuterHandler hp hℓ hwidth hdigest hout)
    (ComputableInPolyTime.const []) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
    (fun x req cache _ result hresult => by
      obtain ⟨hreply, hgrowth⟩ := pmac0OuterHandler_resources hresult
      exact ⟨trivial, hreply.trans (Nat.le_add_left _ _), by omega⟩)
  exact (hrun.map (ComputableInPolyTime.fst encBool pmac0TagCacheEncoding)).isOraclePPT

/-- The outer reduction forwards at most one digest per message. Private table draws
and malformed messages consume no outer calls. -/
theorem isQueryBounded_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) :
    (pmac0OuterReduction p ℓ width digestWidth outWidth A n aux).IsQueryBounded Q := by
  unfold pmac0OuterReduction ProbOracleComp.IsQueryBounded
  rw [OracleComp.isCostBounded_map_iff]
  refine ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 1) (cost' := fun _ => 1) (fun req cache => ?_) hQ []
  simp only [pmac0OuterHandler, StateT.run]
  split_ifs
  · rw [← Nat.zero_add 1]
    refine (ProbOracleComp.IsQueryBounded.sample _).bind fun ⟨digest, cache'⟩ => ?_
    simp only [Functor.map_map, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query ((), digest)
  · exact OracleComp.IsCostBounded.pure _ 1

end Cslib.Crypto.PRF
