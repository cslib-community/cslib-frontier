/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete query preservation and query-bounded multi-key PRF hybrid

Quantitative finite-resource results for the `t`-key PRF experiment
(`CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey`), complementing
`advantage_prfMultiRealGame_prfMultiIdealGame_le` and asymptotic
`PseudorandomFunction.multiKey_constantCount` (`#4088`, `#5293`):

* `Cslib.Crypto.isQueryBounded_prfMultiReduction`: every hybrid reduction
  `prfMultiReduction family t j adversary` preserves the adversary's external query budget `1:1`.
* `Cslib.Crypto.indistinguishableWithin_multiKey_withinQueries`: concrete
  `Game.IndistinguishableWithin` transfer under `Game.WithinQueries`, losing a factor of `t`.

Scope caveat (`Game.WithinQueries`): `Game.WithinQueries` bounds query count on empty auxiliary
input `[]` while leaving machine runtime and description size unbounded. For any length-preserving
`prfRealGame id family` (`key.length = n`), the non-trivial regime of `WithinQueries` is `q ≤ 1`:
once `q ≥ 2`, an unbounded-runtime distinguisher can query two distinct `n`-bit inputs `x₀ ≠ x₁` and
accept iff the reply pair matches `family key` for some `n`-bit `key`, forcing distinguishing
advantage at least `1 - 2 ^ (-n)` (compare `CslibFrontier/Crypto/Computational/MAC/Concrete.lean`
and `lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within` in
`CslibFrontier/Crypto/Computational/LubyRackoff/Concrete.lean` for generic `{Within}`).

## Main results

* `Cslib.Crypto.isQueryBounded_prfMultiReduction`: `1:1` external query preservation for every
  hybrid reduction `prfMultiReduction`.
* `Cslib.Crypto.indistinguishableWithin_multiKey_withinQueries`: concrete
  `Game.IndistinguishableWithin` bound under `Game.WithinQueries` (non-trivial for `q ≤ 1`).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-! ### Exact `1:1` query preservation and `Game.WithinQueries` hybrid bound -/

private theorem isQueryBounded_prfMultiHandler
    (family : List Bool → List Bool → List Bool) (t j n : ℕ) (key : List Bool)
    (q : Fin t × List Bool) (cache : MultiKeyCache t) :
    (prfMultiHandler family t j n key q cache).IsQueryBounded 1 := by
  rcases q with ⟨i, query⟩
  simp only [prfMultiHandler]
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · rw [Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), query))
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- Each hybrid reduction `prfMultiReduction family t j adversary` preserves the adversary's
external query budget `1:1` for arbitrary auxiliary input `aux`. -/
theorem isQueryBounded_prfMultiReduction
    (family : List Bool → List Bool → List Bool) (t j n q : ℕ)
    (adversary : MultiKeyDistinguisher t) (aux : List Bool)
    (hq : (adversary n aux).IsQueryBounded q) :
    (prfMultiReduction family t j adversary n aux).IsQueryBounded q := by
  unfold prfMultiReduction
  have hbind : (do
      let key ← ProbOracleComp.sample (BitString.sampleList (t * n))
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (prfMultiHandler family t j n key))
        (adversary n aux)).run []).IsQueryBounded (0 + q) := by
    refine (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (t * n))).bind
      fun key => ?_
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    exact ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
      (isQueryBounded_prfMultiHandler family t j n key) hq []
  simpa only [Nat.zero_add] using hbind

/-- Concrete `Game.IndistinguishableWithin` bound under `Game.WithinQueries`, losing a factor
of `t`.

Note: because `Game.WithinQueries` leaves machine runtime and description size unbounded, the
non-trivial regime for length-preserving `prfRealGame id family` (`key.length = n`) is `q ≤ 1`;
at `q ≥ 2`, two distinct `n`-bit queries suffice for an unbounded-runtime distinguisher to obtain
advantage at least `1 - 2 ^ (-n)` against `prfIdealGame id id`. -/
theorem indistinguishableWithin_multiKey_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfMultiRealGame family t a n))
      (fun a n => ProbComp.eval (prfMultiIdealGame t a n))
      Game.WithinQueries (fun n q => (t : ℝ≥0) * ε n q) := by
  intro n q adversary hq
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlength adversary n).trans ?_
  calc ∑ j ∈ Finset.range t,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j adversary) n))
      ≤ ∑ _j ∈ Finset.range t, ε n q :=
        Finset.sum_le_sum fun j _ => hPRF n q (prfMultiReduction family t j adversary)
          (isQueryBounded_prfMultiReduction family t j n q adversary [] hq)
    _ = (t : ℝ≥0) * ε n q := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Cslib.Crypto
