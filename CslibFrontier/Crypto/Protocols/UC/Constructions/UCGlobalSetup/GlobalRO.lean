/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Uniform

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
association-list cache `List (List Bool × List Bool)` and draws fresh `outLen κ`-bit outputs using
`sampleWord (outLen κ)` via `Cslib.memoize`.

## Design notes

* **Single-call word sampling (`sampleWord`):** `BitString.sampleList n` draws `n` fair bits
  sequentially (`n` calls). `sampleWord n` draws an `n`-bit word in a single `ProbComp.unifFin`
  call via `dyadicSample` and `BitString.lowBits` (`sampleWord_isQueryBounded`), giving
  `gRO outLen` constant per-activation call budget `1` (`gRO_isBounded`) for every output-length
  function `outLen : ℕ → ℕ`, even unconstrained ones.
* **Function-table representation (`gROFn`):** `RandomOracle.ofList` maps the association-list
  cache of `gRO` to the partial-function cache `RandomOracle.Cache` of `gROFn`, giving identical
  execution distributions (`eval_gRO_run_eq_gROFn`) while exposing `Function.update` commutativity
  for disjoint keys.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sampleWord`: single-call uniform `n`-bit word sampler.
* `Cslib.Crypto.Protocols.UC.gRO`: shared non-programmable global random oracle with list cache.
* `Cslib.Crypto.Protocols.UC.gROFn`: equivalent partial-function-table representation of `gRO`.

## Main results

* `Cslib.Crypto.Protocols.UC.sampleWord_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_sampleWord`: budget and uniform law of `sampleWord`.
* `Cslib.Crypto.Protocols.UC.gRO_isBounded`, `Cslib.Crypto.Protocols.UC.closeEval_gRO_handle`:
  call budget and memoized step law of `gRO`.
* `Cslib.Crypto.Protocols.UC.closeEval_gROFn_handle`,
  `Cslib.Crypto.Protocols.UC.eval_gRO_run_eq_gROFn`: exact equivalence of `gRO` and `gROFn`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: setting of sessions sharing a global functionality queried directly by
  the environment (primary text not inspected; no theorem number claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: underlying UC execution framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open scoped ENNReal

/-! ### Single-call uniform bit-string sampler -/

/-- Single-call uniform `len`-bit word sampler reusing `dyadicSample` and `BitString.lowBits`.
Unlike `BitString.sampleList len` (which makes `len` fair-bit draws), this uses `1` draw regardless
of `len`, so `gRO outLen` has constant call budget `1` for every `outLen : ℕ → ℕ`. -/
def sampleWord (len : ℕ) : ProbComp (List Bool) :=
  BitString.lowBits len <$> dyadicSample (fun _ => len) 0

/-- `sampleWord len` makes at most `1` uniform draw for every word length `len`. -/
theorem sampleWord_isQueryBounded (len : ℕ) : (sampleWord len).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (dyadicSample_isQueryBounded (fun _ => len) 0)

/-- `sampleWord len` has the exact uniform distribution `BitString.uniformList len` on `len`-bit
words. -/
@[simp] theorem eval_sampleWord (len : ℕ) : (sampleWord len).eval = BitString.uniformList len := by
  have hcard : 2 ^ len - 1 + 1 = 2 ^ len := Nat.sub_add_cancel Nat.one_le_two_pow
  let e : Fin (2 ^ len - 1 + 1) ≃ BitString len :=
    (finCongr hcard).trans (BitString.equivFin len).symm
  have hfun : (fun x : Fin (2 ^ len - 1 + 1) => BitString.lowBits len x.val) =
      List.ofFn ∘ e := by
    funext x
    exact BitString.lowBits_eq_ofFn_equivFin_symm len (finCongr hcard x)
  calc (sampleWord len).eval
      = (PMF.uniformOfFintype (Fin (2 ^ len - 1 + 1))).map
          (fun x => BitString.lowBits len x.val) := by
        simp only [sampleWord, dyadicSample, ProbComp.eval_map, ProbComp.eval_bind,
          ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rfl
    _ = ((PMF.uniformOfFintype (Fin (2 ^ len - 1 + 1))).map e).map List.ofFn := by
        rw [hfun, ← PMF.map_comp]
    _ = BitString.uniformList len := by
        rw [PMF.uniformOfFintype_map_equiv e]
        rfl

/-! ### Shared non-programmable global random oracle `gRO` -/

/-- Shared non-programmable global random oracle `gRO outLen` on arbitrary bitstring queries
returning uniform `outLen κ`-bit bitstrings via `Cslib.memoize`. The state holds only the lazy
association list `List (List Bool × List Bool)`. -/
def gRO (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := List (List Bool × List Bool)
    init := pure []
    handle := fun q cache =>
      ProbOracleComp.sample ((memoize (fun _ => sampleWord (outLen κ)) q).run cache) }

/-- `gRO outLen κ` makes at most `1` call per activation on every cache state. -/
theorem gRO_isBounded (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q cache => ?_⟩
  refine Machine.isQueryBounded_sample ?_
  change (memoize (fun _ => sampleWord (outLen κ)) q cache).IsQueryBounded 1
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    rw [memoize_of_none _ _ _ h]
    exact ((sampleWord_isQueryBounded (outLen κ)).bind fun v =>
      OracleComp.IsCostBounded.pure (v, (q, v) :: cache) 0).mono (by omega)

/-- Closed evaluation of one `gRO outLen κ` activation reduces directly to `Cslib.memoize` over
`BitString.uniformList (outLen κ)`. -/
theorem closeEval_gRO_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) =
      memoize (fun _ => BitString.uniformList (outLen κ)) q cache := by
  dsimp only [gRO, StateT.run]
  rw [Machine.closeEval_sample, ProbComp.eval_memoize]
  simp only [eval_sampleWord]

/-! ### Partial-function-table representation `gROFn` -/

/-- Equivalent partial-function-table representation of `gRO outLen`: stores a map
`RandomOracle.Cache (netSpec (List Bool) (List Bool))` updated via `Function.update`, avoiding
association-list ordering when reasoning about disjoint oracle queries. -/
def gROFn (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := RandomOracle.Cache (netSpec (List Bool) (List Bool))
    init := pure (fun _ => none)
    handle := fun q table =>
      match table q with
      | some v => pure (v, table)
      | none =>
        (fun v => (v, Function.update table q (some v))) <$>
          ProbOracleComp.sample (sampleWord (outLen κ)) }

/-- Closed evaluation of one `gROFn outLen κ` activation matches `RandomOracle.answer`. -/
theorem closeEval_gROFn_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (table : RandomOracle.Cache (netSpec (List Bool) (List Bool))) :
    Machine.closeEval (((gROFn outLen κ).handle q).run table) =
      RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) q table := by
  dsimp only [gROFn, StateT.run, RandomOracle.answer]
  cases h : table q with
  | some v => simp only [Machine.closeEval_pure]
  | none => simp only [Machine.closeEval_map, Machine.closeEval_sample, eval_sampleWord]

/-- `RandomOracle.ofList` intertwines each activation of `gRO` with `gROFn`. -/
private theorem handle_gROFn_ofList (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    ((gROFn outLen κ).handle q).run (RandomOracle.ofList cache) =
      Prod.map _root_.id RandomOracle.ofList <$> ((gRO outLen κ).handle q).run cache := by
  dsimp only [gROFn, gRO, StateT.run, RandomOracle.ofList]
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    simp only [ProbOracleComp.sample_pure, map_pure, Prod.map_apply, _root_.id_eq]
  | none =>
    rw [memoize_of_none _ _ _ h]
    simp only [bind_pure_comp, ProbOracleComp.sample_map, Functor.map_map]
    congr 1
    funext v
    simp only [Prod.map_apply, _root_.id_eq, RandomOracle.ofList_cons]

/-- Running any program against `gRO outLen κ` yields the same output distribution as running it
against `gROFn outLen κ`. -/
theorem eval_gRO_run_eq_gROFn (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (program : ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    ((gRO outLen κ).run program).eval = ((gROFn outLen κ).run program).eval := by
  simp only [Machine.run, Machine.link, gRO, gROFn, ProbOracleComp.sample_pure, pure_bind]
  have h := Machine.runFrom_map_state (gROFn outLen κ) (gRO outLen κ) RandomOracle.ofList
    (handle_gROFn_ofList outLen κ) program []
  rw [RandomOracle.ofList_nil] at h
  dsimp only [gROFn, gRO] at h
  rw [h, Functor.map_map]
  rfl

end Cslib.Crypto.Protocols.UC

end
