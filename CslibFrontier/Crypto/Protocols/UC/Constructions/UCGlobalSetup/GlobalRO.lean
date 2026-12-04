/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.BitString.Word
public import CslibFrontier.Languages.Probabilistic.Memoize

/-!
# Shared Non-Programmable Global Random Oracle Setup (`gRO`)

This module defines the shared non-programmable global random oracle setup `gRO` for the
global-setup UC execution model of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`, whose
externalized global-setup setting originates with [CanettiDPW2007] (the TCC 2007 / ePrint 2006/432
primary text was not inspected, and no theorem number is claimed from it).

Unlike the local random oracle `fro`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`), `gRO outLen` is a
`GlobalSetup` whose live lazy cache is shared across the protocol, the adversary or simulator, and
the environment. Because `GlobalSetup` already receives `κ : ℕ`, `gRO outLen κ` stores only its
association-list cache `List (List Bool × List Bool)` and draws fresh `outLen κ`-bit outputs in a
single `ProbComp.unifFin` query using `BitString.sampleWord (outLen κ)`
(`CslibFrontier/Languages/Probabilistic/BitString/Word.lean`) via `Cslib.memoize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gRO`: shared non-programmable global random oracle with list cache.

## Main results

* `Cslib.Crypto.Protocols.UC.gRO_isBounded`, `Cslib.Crypto.Protocols.UC.closeEval_gRO_handle`:
  constant per-activation call budget (`1`) and memoized step law of `gRO`.
* `Cslib.Crypto.Protocols.UC.gRO_runFrom_query_bind_query`,
  `Cslib.Crypto.Protocols.UC.eval_gRO_runFrom_query_const`: repeated-query and single-query
  laws directly on `gRO`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: setting of sessions sharing a global functionality queried directly by
  the environment (primary text not inspected; no theorem number claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: underlying UC execution framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Shared non-programmable global random oracle `gRO` -/

/-- Shared non-programmable global random oracle `gRO outLen` on arbitrary bitstring queries
returning uniform `outLen κ`-bit bitstrings via `Cslib.memoize`. The state holds only the lazy
association list `List (List Bool × List Bool)`. -/
def gRO (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := List (List Bool × List Bool)
    init := pure []
    handle := fun q cache =>
      ProbOracleComp.sample ((memoize (fun _ => BitString.sampleWord (outLen κ)) q).run cache) }

/-- `gRO outLen κ` makes at most `1` call per activation on every cache state. -/
theorem gRO_isBounded (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q cache => ?_⟩
  refine Machine.isQueryBounded_sample ?_
  change (memoize (fun _ => BitString.sampleWord (outLen κ)) q cache).IsQueryBounded 1
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    rw [memoize_of_none _ _ _ h]
    exact ((BitString.sampleWord_isQueryBounded (outLen κ)).bind fun v =>
      OracleComp.IsCostBounded.pure (v, (q, v) :: cache) 0).mono (by omega)

/-- Closed evaluation of one `gRO outLen κ` activation reduces directly to `Cslib.memoize` over
`BitString.uniformList (outLen κ)`. -/
theorem closeEval_gRO_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) =
      memoize (fun _ => BitString.uniformList (outLen κ)) q cache := by
  dsimp only [gRO, StateT.run]
  rw [Machine.closeEval_sample, ProbComp.eval_memoize]
  simp only [BitString.eval_sampleWord]

/-- Querying `gRO` twice in sequence at the same key `q` from any `cache` equals making one
query and passing the single sampled digest `(v, v)` to the continuation. -/
theorem gRO_runFrom_query_bind_query (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) {α : Type}
    (cont : List Bool → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    (gRO outLen κ).runFrom
        (do let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v₁ v₂) cache =
      (gRO outLen κ).runFrom
        (do let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v v) cache := by
  simp only [Machine.runFrom_bind, Machine.runFrom_query, gRO, StateT.run]
  cases h : cache.lookup q with
  | some v =>
    simp only [memoize_of_some _ _ _ _ h, ProbOracleComp.sample_pure, pure_bind]
  | none =>
    simp only [memoize_of_none _ _ _ h, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
      bind_assoc, pure_bind]
    congr 1
    funext v
    have hhit : ((q, v) :: cache).lookup q = some v := by simp [List.lookup]
    simp only [memoize_of_some _ _ _ _ hhit, ProbOracleComp.sample_pure, pure_bind]

/-- Running a single-query `gRO` program that returns a constant `a` evaluates to `PMF.pure a`. -/
theorem eval_gRO_runFrom_query_const (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) {α : Type} (a : α) :
    (Prod.fst <$> Machine.closeProgram ((gRO outLen κ).runFrom
      (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q >>= fun _ => pure a)
      cache)).eval = PMF.pure a := by
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, gRO, StateT.run]
  cases h : cache.lookup q with
  | some v =>
    simp only [memoize_of_some _ _ _ _ h, ProbOracleComp.sample_pure, pure_bind, map_pure,
      Machine.closeProgram_pure, ProbComp.eval_pure]
  | none =>
    simp only [memoize_of_none _ _ _ h, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      bind_assoc, pure_bind, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_const]

end Cslib.Crypto.Protocols.UC
