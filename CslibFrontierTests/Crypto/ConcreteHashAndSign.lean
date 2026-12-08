/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.HashAndSign
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Concrete signing-query preservation tests for `HashAndSign.baseForger`

Standalone private tests (`0` `public import`s, `0` exported user declarations) exercising
`HashAndSign.isQueryBounded_baseForger` on the `1`-query `WordSignatureScheme.fixedPairForger` and
on an explicit `2`-query `Forger` with a matching `1`-query refutation via
`ProbOracleComp.IsQueryBounded.length_transcript_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHashAndSign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-- Concrete two-query word forger querying `[]` and `[true]` before returning a forgery pair. -/
private def twoQueryForger : Forger := fun _ _ => do
  let _ ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
  let sig₂ ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [true])
  return ([false], sig₂)

private theorem isQueryBounded_twoQueryForger (n : ℕ) (pk : List Bool) :
    (twoQueryForger n pk).IsQueryBounded 2 := by
  unfold twoQueryForger
  have hq₁ :
      (List.take 2 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), [])).IsQueryBounded 1 := by
    simpa [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
  have hq₂ :
      (List.take 2 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), [true])).IsQueryBounded 1 := by
    simpa [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), [true])
  exact hq₁.bind fun _ =>
    hq₂.bind fun sig₂ => OracleComp.IsCostBounded.pure ([false], sig₂) 0

/-- Exact `1`-query preservation for `WordSignatureScheme.fixedPairForger`. -/
example (n : ℕ) (pk₀ : List Bool) :
    (HashAndSign.baseForger (fun s _ => s) id
      (WordSignatureScheme.fixedPairForger id [] [true]) n pk₀).IsQueryBounded 1 :=
  HashAndSign.isQueryBounded_baseForger (fun s _ => s) id
    (WordSignatureScheme.fixedPairForger id [] [true]) fun _ _ =>
      WordSignatureScheme.isQueryBounded_fixedPairForger id [] [true] n _

/-- Exact `2`-query preservation for `twoQueryForger` under arbitrary `H` and `bound`. -/
example (H : List Bool → List Bool → List Bool) (bound : ℕ → ℕ) (n : ℕ) (pk₀ : List Bool) :
    (HashAndSign.baseForger H bound twoQueryForger n pk₀).IsQueryBounded 2 :=
  HashAndSign.isQueryBounded_baseForger H bound twoQueryForger fun _ _ =>
    isQueryBounded_twoQueryForger n _

/-- Exact boundary witness: `baseForger ... twoQueryForger 0 []` cannot satisfy a `1`-query
budget, because running it against a constant-`[]` oracle produces a length-`2` transcript. -/
example :
    ¬ (HashAndSign.baseForger (fun s _ => s) id twoQueryForger 0 []).IsQueryBounded 1 := by
  intro hbound
  let constOracle : (Unit × List Bool) → StateT Unit PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  have hmem :
      ((([], ([] : List Bool)), (), [⟨((), []), []⟩, ⟨((), []), []⟩]) :
        (List Bool × List Bool) × Unit ×
          OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript constOracle)
        (HashAndSign.baseForger (fun s _ => s) id twoQueryForger 0 []) ((), [])).support := by
    simp only [HashAndSign.baseForger, twoQueryForger, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, OracleComp.interpret_bind,
      OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
      StateT.run_bind, StateT.run_map, StateT.run_pure, id_eq]
    simp only [StateT.run, HashAndSign.hashSigningHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query,
      OracleComp.withTranscript, constOracle]
    simp
  have hle := hbound.length_transcript_le constOracle hmem
  simp at hle

end CslibFrontierTests.Crypto.ConcreteHashAndSign
