/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.IdealDigest
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.RealizePPT

/-!
# The PMAC0 inner-table reduction

The reduction simulates the outer interface of PMAC0 ([BonehShoup2023], v0.6,
§6.11, Figure 6.9). It samples an outer key once and evaluates the XOR digest by
forwarding position-tagged blocks to its challenge oracle.

## Main definitions

* `Cslib.Crypto.PRF.pmac0DigestReduction`: the inner-table distinguisher.

## Main results

* `Cslib.Crypto.PRF.isOraclePPT_pmac0DigestReduction`: uniform strict oracle PPT.
* `Cslib.Crypto.PRF.isQueryBounded_pmac0DigestReduction`: at most `Q * ℓ` tagged calls.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestReduction`: preserve tagged request invariants.
* `Cslib.Crypto.PRF.run_pmac0DigestReduction_randomFunctionOracle`: exact fixed-table simulation.
* `Cslib.Crypto.PRF.runState_pmac0DigestReduction`: simulation with shared inner oracle state.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM

private def pmac0DigestHandler (p ℓ width digestWidth outWidth : ℕ)
    (outer : List Bool → List Bool → List Bool) (key : List Bool) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  if pmac0MessageWordValid p ℓ width request.2 then
    (fun digest => (prfOracle outer digestWidth key digest).take outWidth) <$>
      pmac0DigestQueries ℓ width digestWidth request.2
  else pure []

/-- Simulate the PMAC0 word oracle with an independent uniform `n`-bit outer key.
Reject invalid messages without making calls. Apply the outer function to a full-width
digest and return at most `outWidth n` bits. A short digest gives the empty reply. -/
noncomputable def pmac0DigestReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => do
    let key ← ProbOracleComp.sample (BitString.sampleList n)
    ProbOracleComp.simulate (pmac0DigestHandler (p n) (ℓ n) (width n) (digestWidth n)
      (outWidth n) outer key) (A n aux)

/-- Each valid message causes at most `ℓ n` external calls, and sampling the key needs none. -/
theorem isQueryBounded_pmac0DigestReduction
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool} (hQ : (A n aux).IsQueryBounded Q) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).IsQueryBounded
      (Q * ℓ n) := by
  rw [pmac0DigestReduction, ← Nat.zero_add (Q * ℓ n)]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun key => ?_
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => ℓ n) (fun request => ?_)
    (hQ.mul_of_le fun q => by cases q <;> simp)
  unfold pmac0DigestHandler
  split_ifs
  · rw [OracleComp.isCostBounded_map_iff]
    exact UHF.isQueryBounded_xorHashWordQueries _ _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- A request property preserved by digest evaluation on valid words is preserved by
the reduction on all adversary traces. -/
theorem queriesSatisfy_pmac0DigestReduction
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) {valid : List Bool → Prop}
    (hvalid : ∀ word, pmac0MessageWordValid (p n) (ℓ n) (width n) word = true →
      (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) word).QueriesSatisfy
        (fun q => valid q.2)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).QueriesSatisfy
      (fun q => valid q.2) := by
  rw [pmac0DigestReduction]
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun key => ?_
  refine ProbOracleComp.queriesSatisfy_simulate (fun request => ?_) _
  unfold pmac0DigestHandler
  split_ifs with h
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (hvalid request.2 h)
  · exact OracleComp.QueriesSatisfy.pure _

/-- Caller context for `pmac0DigestReduction` after sampling the outer key. -/
private structure DigestCaller where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Auxiliary input word passed to the distinguisher `A`. -/
  aux : List Bool
  /-- Sampled outer PRF key word. -/
  key : List Bool

/-- Purely private right-nested `encProd` layout of `DigestCaller`:
`(secParam, (aux, key))` encoded with `encUnary`, `encBits`, `encBits`. -/
private enc_structure encDigestCaller : DigestCaller where
  secParam : encUnary, aux : encBits, key : encBits

/-- Polynomial-time schedules, a polynomial-time outer evaluator and a strict oracle-PPT
test give a strict oracle-PPT reduction, including against arbitrary inner reply lengths. -/
theorem isOraclePPT_pmac0DigestReduction {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hd : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    (houter : ComputableInPolyTime (fun x : List Bool × List Bool => outer x.1 x.2)
      (encProd encBits encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) := by
  have hhandler :
      IsOraclePPTOn (encProd encDigestCaller (encProd (encFinEnum Unit) encBits)) encBits
      (fun x => pmac0DigestHandler (p x.1.secParam) (ℓ x.1.secParam) (width x.1.secParam)
        (digestWidth x.1.secParam) (outWidth x.1.secParam) outer x.1.key x.2) := by
    have _ := computableInPolyTime_pmac0MessageWordValid hp hℓ hw
    have _ := isOraclePPTOn_pmac0DigestQueries hℓ hw hd
    have _ : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
        prfOracle outer x.1 x.2.1 x.2.2) (encProd encUnary (encProd encBits encBits)) encBits :=
      computableInPolyTime_prfOracle_comp houter (by realize_ppt) (by realize_ppt) (by realize_ppt)
    realize_ppt [pmac0DigestHandler]
  have hsim : IsOraclePPTOn encDigestCaller encBool (fun c => ProbOracleComp.simulate
      (pmac0DigestHandler (p c.secParam) (ℓ c.secParam) (width c.secParam)
        (digestWidth c.secParam) (outWidth c.secParam) outer c.key) (A c.secParam c.aux)) :=
    hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
      (prepare := fun c : DigestCaller => (c.secParam, c.aux)) (by realize_ppt) hhandler
  have _ := hsim.preprocess (input := encProd (encProd encUnary encBits) encBits)
    (prepare := fun pair : (ℕ × List Bool) × List Bool =>
      (⟨pair.1.1, pair.1.2, pair.2⟩ : DigestCaller)) (by realize_ppt)
  realize_ppt [pmac0DigestReduction]

/-- A deterministic inner oracle can truncate its replies to the digest width. -/
theorem run_pmac0DigestReduction_take_reply (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (table : List Bool → List Bool) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure ((table q.2).take (digestWidth n))) =
      (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure (table q.2)) := by
  simp only [pmac0DigestReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate]
  congr 1 with key
  congr 1 with request
  unfold pmac0DigestHandler
  split_ifs
  · simp only [ProbOracleComp.run_map, pmac0DigestQueries, UHF.run_xorHashWordQueries_take_reply]
  · rfl

/-- Against a fixed tagged table, the reduction gives the adversary the exact table
digest under the sampled outer key. Invalid words receive empty replies. -/
theorem run_pmac0DigestReduction_randomFunctionOracle (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (table : BitString (ℓ n + width n) → BitString (digestWidth n)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure (randomFunctionOracle (ℓ n + width n) table q.2)) = (do
      let key ← BitString.sampleList n
      (A n aux).run fun q => pure (if pmac0MessageWordValid (p n) (ℓ n) (width n) q.2 then
        (outer key (List.ofFn (pmac0DigestFromTable (ℓ n) (width n) table q.2))).take (outWidth n)
        else [])) := by
  simp only [pmac0DigestReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate]
  congr 1 with key
  congr 1 with request
  unfold pmac0DigestHandler
  split_ifs
  · simp [run_pmac0DigestQueries_randomFunctionOracle table, prfOracle]
  · exact ProbOracleComp.run_pure _ _

/-- A stateful inner oracle shares its state across the message queries of the reduction.
The sampled outer key supplies the same guarded evaluator for each query. -/
theorem runState_pmac0DigestReduction {σ : Type} (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → StateT σ ProbComp (List Bool)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).runState oracle = (do
      let key ← StateT.lift (BitString.sampleList n)
      (A n aux).runState fun request => if pmac0MessageWordValid (p n) (ℓ n) (width n) request.2
        then (fun digest => (prfOracle outer (digestWidth n) key digest).take (outWidth n)) <$>
          (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState oracle
        else pure []) := by
  have hstep (key : List Bool) (request : Unit × List Bool) :
      (pmac0DigestHandler (p n) (ℓ n) (width n) (digestWidth n) (outWidth n)
        outer key request).runState oracle =
      if pmac0MessageWordValid (p n) (ℓ n) (width n) request.2 then
        (fun digest => (prfOracle outer (digestWidth n) key digest).take (outWidth n)) <$>
          (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState oracle
      else pure [] := by
    unfold pmac0DigestHandler
    split_ifs
    · exact ProbOracleComp.runState_map _ _ _
    · rfl
  simp only [pmac0DigestReduction, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample]
  congr 1 with key
  rw [show (ProbOracleComp.simulate
      (pmac0DigestHandler (p n) (ℓ n) (width n) (digestWidth n) (outWidth n) outer key)
      (A n aux)).runState oracle =
      (A n aux).runState (fun q => (pmac0DigestHandler
        (p n) (ℓ n) (width n) (digestWidth n) (outWidth n) outer key q).runState oracle)
    from ProbOracleComp.interpret_simulate ..]
  simp only [hstep]

end Cslib.Crypto.PRF
