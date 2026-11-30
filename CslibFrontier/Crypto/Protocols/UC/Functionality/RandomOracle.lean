/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Probability.PMF.Union

/-!
# Ideal Local Random Oracle Functionality

This module defines the ideal single-session local random oracle functionality
$\mathcal{F}_{\mathrm{ro}}$ (`fro`) in this library's call-bounded, static-corruption UC port
model (`CslibFrontier.Crypto.Protocols.UC.Execution`).

All parties (`onInput i q`) and the adversary (`onBackdoor q`) share one lazily sampled
association-list cache via `Cslib.memoize`. Because `IdealFunctionality` does not pass `κ` into
`onInput` or `onBackdoor`, `RandomOracleState` records `κ` at initialization. For
`κ`-dependent output lengths, `froDyadic` draws a uniform `bits κ`-bit natural number in a single
`ProbComp.unifFin` call (`dyadicSample`), yielding an unconditional `IsBounded 1` budget on every
state.

## Scope and model notes

* `fro` models a **local** single-session random oracle: when composed inside a hybrid protocol,
  the ideal-world simulator owns and may program the oracle cache internally. This is in
  contrast with setup that is global, which a simulator does not control; [CanettiDPW2007]
  studies that setting and is cited here only for the contrast.
* The constructors `fro`, `froUniform` and `froDyadic` ask for lawful equality on `Query`, so
  that a repeated query returns the cached answer (`evalRandomOracle_repeat`).
* Callers needing session-tagged queries can instantiate the polymorphic `Query` parameter with a
  session-prefixed query type.
* `Protocol.PolyBounded` counts oracle calls and private coin draws only; local computation is
  unbounded.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RandomOracleState`, `Cslib.Crypto.Protocols.UC.evalRandomOracle`,
  `Cslib.Crypto.Protocols.UC.fro`: generic ideal local random oracle.
* `Cslib.Crypto.Protocols.UC.froUniform`: fixed-range uniform random oracle over a finite `Value`.
* `Cslib.Crypto.Protocols.UC.dyadicSample`, `Cslib.Crypto.Protocols.UC.froDyadic`: computable
  single-call uniform `bits κ`-bit sampler and local random oracle over `ℕ`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_dyadicSample_apply`,
  `Cslib.Crypto.Protocols.UC.eval_dyadicSample_le`,
  `Cslib.Crypto.Protocols.UC.toOuterMeasure_dyadicSample_mem_list_le`.
* `Cslib.Crypto.Protocols.UC.fro_polyBounded`, `Cslib.Crypto.Protocols.UC.froUniform_polyBounded`,
  `Cslib.Crypto.Protocols.UC.froDyadic_polyBounded`.
* `Cslib.Crypto.Protocols.UC.evalRandomOracle_secParam_eq`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracle_repeat`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on the UC framework
  (ideal functionalities and hybrid protocols). The port model used here is this library's own.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background on global setup, with which the local oracle of this
  module is contrasted. No functionality of that paper is formalized here.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal

/-! ### State and core functionality -/

/-- Private state of `fro`: stores the initialization security parameter and the lazy cache. -/
structure RandomOracleState (Query Value : Type) : Type where
  /-- Security parameter captured when `fro` is initialized. -/
  secParam : ℕ
  /-- Association list mapping previously queried inputs to their sampled outputs. -/
  cache : List (Query × Value) := []
  deriving DecidableEq, Repr

/-- One lazy random-oracle evaluation reading `s.secParam` and updating `s.cache` via `memoize`. -/
def evalRandomOracle {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) :
    StateT (RandomOracleState Query Value) ProbComp Value := fun s => do
  let (v, cache') ← (memoize (sample s.secParam) q).run s.cache
  return (v, { s with cache := cache' })

/-- Ideal single-session local random oracle $\mathcal{F}_{\mathrm{ro}}$ for `n` parties.
All party ports (`onInput i q`) and the backdoor (`onBackdoor q`) share one lazy cache; honest
party queries are not leaked to the adversary.

The distribution of a fresh answer is supplied by the caller: `sample κ q` is drawn the first
time that `q` is asked, and it need not be uniform. `froUniform` and `froDyadic` are the
specialisations to uniform draws.

Equality on `Query` has to be lawful. Then a repeated query finds its own cache entry and gets
the same answer at every port (`evalRandomOracle_repeat`); with an equality that does not
recognise its own keys the memoised sampler would not be a random function. The raw step
`evalRandomOracle` and its call-count lemmas do not need this. The definition itself does not
use the instance either: it is part of the contract of the interface, which is why the
unused-arguments linter is silenced here. -/
@[nolint unusedArguments]
def fro (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) :
    IdealFunctionality n Query Value Query Value where
  State := RandomOracleState Query Value
  init κ _ := pure { secParam := κ, cache := [] }
  onInput _ q := do
    let v ← evalRandomOracle sample q
    return some v
  onBackdoor q := evalRandomOracle sample q

/-- Fixed-range uniform random oracle over any nonempty finite `Value` (e.g. `BitVec ℓ`). -/
noncomputable def froUniform (n : ℕ) (Query Value : Type) [BEq Query] [LawfulBEq Query]
    [Fintype Value] [Nonempty Value] :
    IdealFunctionality n Query Value Query Value :=
  fro n fun _ _ => ProbComp.uniform Value

/-- Computable single-call uniform sampler over `{0, ..., 2 ^ bits κ - 1} ⊆ ℕ`.
Returns `0` with probability `1` when `bits κ = 0`. -/
def dyadicSample (bits : ℕ → ℕ) (κ : ℕ) : ProbComp ℕ := do
  let x ← ProbComp.unifFin (2 ^ bits κ - 1)
  return x.val

/-- Computable local random oracle returning uniform `bits κ`-bit natural numbers in 1 call. -/
def froDyadic (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query] (bits : ℕ → ℕ) :
    IdealFunctionality n Query ℕ Query ℕ :=
  fro n fun κ _ => dyadicSample bits κ

/-! ### Distribution and budget lemmas for `dyadicSample` -/

/-- `dyadicSample` uses at most one uniform draw for every security parameter. -/
theorem dyadicSample_isQueryBounded (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).IsQueryBounded 1 := by
  simpa only [dyadicSample, ProbComp.unifFin, Nat.add_zero] using
    (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1)
      (2 ^ bits κ - 1)).bind fun x => OracleComp.IsCostBounded.pure x.val 0

/-- Exact point-mass formula for `dyadicSample`: uniform on `{0, ..., 2 ^ bits κ - 1}`. -/
theorem eval_dyadicSample_apply (bits : ℕ → ℕ) (κ y : ℕ) :
    (dyadicSample bits κ).eval y = if y < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0 := by
  have hcard : 2 ^ bits κ - 1 + 1 = 2 ^ bits κ := Nat.sub_add_cancel Nat.one_le_two_pow
  have heval : (dyadicSample bits κ).eval =
      (PMF.uniformOfFintype (Fin (2 ^ bits κ - 1 + 1))).map Fin.val := by
    simp only [dyadicSample, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
    rfl
  rw [heval, PMF.map_apply]
  split_ifs with hy
  · let x₀ : Fin (2 ^ bits κ - 1 + 1) := ⟨y, by omega⟩
    rw [tsum_eq_single x₀]
    · simp [x₀, PMF.uniformOfFintype_apply, hcard]
    · intro x hx
      have hne : y ≠ x.val := fun h => hx (Fin.ext h.symm)
      simp [hne]
  · refine tsum_eq_zero_iff.mpr fun x => ?_
    have hne : y ≠ x.val := by omega
    simp [hne]

/-- Every outcome of `dyadicSample` has probability at most `2 ^ (-bits κ)`. -/
theorem eval_dyadicSample_le (bits : ℕ → ℕ) (κ y : ℕ) :
    (dyadicSample bits κ).eval y ≤ ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  rw [eval_dyadicSample_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- A `dyadicSample` draw lands in `keys` with probability at most `keys.length / 2 ^ bits κ`. -/
theorem toOuterMeasure_dyadicSample_mem_list_le (bits : ℕ → ℕ) (κ : ℕ) (keys : List ℕ) :
    (dyadicSample bits κ).eval.toOuterMeasure {y | y ∈ keys} ≤
      keys.length * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  refine Cslib.Probability.PMF.toOuterMeasure_mem_list_le (dyadicSample bits κ).eval id
    (fun y => ?_) keys
  simpa only [id_eq, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using
    eval_dyadicSample_le bits κ y

/-! ### Evaluation, call budgets, and consistency of `fro` -/

/-- Evaluating `evalRandomOracle` matches `memoize` on the evaluated sampler, keeping `secParam`. -/
theorem eval_evalRandomOracle {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value) :
    ((evalRandomOracle sample q).run s).eval =
      (memoize (fun q' => (sample s.secParam q').eval) q s.cache).map
        fun (v, cache') => (v, { s with cache := cache' }) := by
  change (ProbComp.eval ((memoize (sample s.secParam) q s.cache) >>= fun (v, cache') =>
      pure (v, { s with cache := cache' }))) = _
  rw [ProbComp.eval_bind, ProbComp.eval_memoize]
  rfl

/-- Call bound on one `evalRandomOracle` step whenever the sampler makes at most `B` calls. -/
theorem evalRandomOracle_isQueryBounded {Query Value : Type} [BEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) (q : Query) (s : RandomOracleState Query Value) :
    ((evalRandomOracle sample q).run s).IsQueryBounded B := by
  change ((memoize (sample s.secParam) q s.cache) >>= fun (v, cache') =>
    pure (v, { s with cache := cache' })).IsQueryBounded B
  cases h : s.cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    exact ((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      OracleComp.IsCostBounded.pure _ B).mono (by omega)
  | none =>
    rw [memoize_of_none _ _ _ h]
    exact (((hB s.secParam q).bind fun v =>
      OracleComp.IsCostBounded.pure (v, (q, v) :: s.cache) 0).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `fro` has per-activation call budget `B` whenever its sampler makes at most `B` calls. -/
theorem fro_isBounded (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) (κ : ℕ) (C : Finset (Fin n)) :
    ((fro n sample).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨_, q⟩ | q
  · exact Machine.isQueryBounded_sample (((evalRandomOracle_isQueryBounded hB q s).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega))
  · exact Machine.isQueryBounded_sample (evalRandomOracle_isQueryBounded hB q s)

/-- `fro` has constant polynomial call budget `Polynomial.C B` when its sampler uses `≤ B` calls. -/
theorem fro_polyBounded (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) :
    (fro n sample).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fro_isBounded n hB κ C

/-- `froUniform` makes at most `1` call per activation. -/
theorem froUniform_isBounded (n : ℕ) (Query Value : Type) [BEq Query] [LawfulBEq Query]
    [Fintype Value] [Nonempty Value] (κ : ℕ) (C : Finset (Fin n)) :
    ((froUniform n Query Value).toProtocol κ C).IsBounded 1 :=
  fro_isBounded n (fun _ _ => by
    rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1)
        (Fintype.card Value - 1))) κ C

/-- `froUniform` has polynomial call budget `1`. -/
theorem froUniform_polyBounded (n : ℕ) (Query Value : Type) [BEq Query] [LawfulBEq Query]
    [Fintype Value] [Nonempty Value] :
    (froUniform n Query Value).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact froUniform_isBounded n Query Value κ C

/-- `froDyadic` makes at most `1` call per activation on every state. -/
theorem froDyadic_isBounded (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    ((froDyadic n Query bits).toProtocol κ C).IsBounded 1 :=
  fro_isBounded n (fun κ' _ => dyadicSample_isQueryBounded bits κ') κ C

/-- `froDyadic` has polynomial call budget `1`. -/
theorem froDyadic_polyBounded (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) :
    (froDyadic n Query bits).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact froDyadic_isBounded n Query bits κ C

/-- Every supported transition of `evalRandomOracle` preserves `s.secParam`. -/
theorem evalRandomOracle_secParam_eq {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value)
    {v : Value} {s' : RandomOracleState Query Value}
    (h : (v, s') ∈ ((evalRandomOracle sample q).run s).eval.support) :
    s'.secParam = s.secParam := by
  rw [eval_evalRandomOracle, PMF.mem_support_map_iff] at h
  obtain ⟨⟨_, _⟩, _, heq⟩ := h
  cases heq
  rfl

/-- Two immediate evaluations of `evalRandomOracle` at the same query return identical values and
sample at most once. -/
theorem evalRandomOracle_repeat {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value) :
    (do
      let (v₁, s₁) ← (evalRandomOracle sample q).run s
      let (v₂, s₂) ← (evalRandomOracle sample q).run s₁
      return ((v₁, v₂), s₂)) =
    (do
      let (v, s₁) ← (evalRandomOracle sample q).run s
      return ((v, v), s₁)) := by
  cases h : s.cache.lookup q with
  | some v =>
    simp only [evalRandomOracle, StateT.run, memoize_of_some _ _ _ _ h, bind_pure_comp,
      map_pure, pure_bind]
  | none =>
    simp only [evalRandomOracle, StateT.run, memoize_of_none _ _ _ h, bind_assoc, pure_bind]
    congr 1 with v
    have hhit : ((q, v) :: s.cache).lookup q = some v := by simp [List.lookup]
    simp only [memoize_of_some _ _ _ _ hhit, pure_bind]

end Cslib.Crypto.Protocols.UC
