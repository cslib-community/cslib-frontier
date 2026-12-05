/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.IndexedSignature.Counter
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Concrete query-bounded security for counter indexed signatures

This module layers concrete `WithinKeyedQueries` query-budget accounting and conditional
`Game.SuccWithin` transfers over
`CslibFrontier.Crypto.Computational.IndexedSignature.Counter`:

* **Counter query accounting (`counterForger_isQueryBounded`,
  `counterForger_isQueryBounded_capacity`)**: `counterForger` makes at most `S.capacity n`
  external queries regardless of how many queries the adversary issues, and maps every `q`-query
  forger to a `min q (S.capacity n)`-query indexed forger.
* **Honest step transfer (`counterEufCmaGame_succWithin_of_reduction_le`)**: because
  `IndexedSignatureScheme` stores asymptotic `IsPPT` fields rather than explicit step clocks,
  this conditional algebraic step helper (`#5285`, `#11120`) transfers query-bounded
  `Game.SuccWithin` bounds without proving halting runtime bounds.

Note: `doubleHandler`, `doubleForgerAt`, and `doubleForger` in
`CslibFrontier.Crypto.Computational.IndexedSignature.Double` are not marked `@[expose]`, so
query accounting for `doubleForger` is left out rather than adding `import all`.

## Main definitions

* `Cslib.Crypto.IndexedSignatureScheme.WithinKeyedQueries`: uniform per-public-key query budget.

## Main results

* `Cslib.Crypto.IndexedSignatureScheme.counterForger_isQueryBounded`,
  `Cslib.Crypto.IndexedSignatureScheme.withinKeyedQueries_counterForger`: exact
  `min q (S.capacity n)` query bound for `counterForger`.
* `Cslib.Crypto.IndexedSignatureScheme.counterEufCmaGame_succWithin_of_reduction_le`: conditional
  query-bounded `Game.SuccWithin` transfer for `counterEufCmaGame`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 14.6.1 (construction `(14.4)` at `q = 2`) and 14.6.4.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace IndexedSignatureScheme

/-! ### Uniform per-key query budgets -/

/-- At parameter `n`, every execution `adversary n pk` makes at most `q` external oracle queries
across all verification keys `pk : List Bool`. Unlike `Game.WithinQueries`, which constrains only
the empty auxiliary word `[]`, keyed signature and indexed-signature experiments pass a sampled
public key `pk` to the forger. -/
def WithinKeyedQueries {α : Type} (n q : ℕ)
    (adversary : ℕ → List Bool → WordOracleComp Unit α) : Prop :=
  ∀ pk : List Bool, (adversary n pk).IsQueryBounded q

theorem WithinKeyedQueries.withinQueries {α : Type} {n q : ℕ}
    {adversary : ℕ → List Bool → WordOracleComp Unit α} (h : WithinKeyedQueries n q adversary) :
    Game.WithinQueries n q adversary :=
  h []

theorem WithinKeyedQueries.mono {α : Type} {n q₁ q₂ : ℕ} (hle : q₁ ≤ q₂)
    {adversary : ℕ → List Bool → WordOracleComp Unit α} (h : WithinKeyedQueries n q₁ adversary) :
    WithinKeyedQueries n q₂ adversary :=
  fun pk => (h pk).mono hle

/-! ### Query-count bounds for `counterForger` -/

private theorem isQueryBounded_run_counterHandler (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) {α : Type} (prog : WordOracleComp Unit α) (j : ℕ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (S.counterHandler n bound)) prog).run j).IsQueryBounded (S.capacity n - j) := by
  induction prog generalizing j with
  | pure a => exact .pure (a, j) (S.capacity n - j)
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (S.counterHandler n bound)) (cont a)).run j).IsQueryBounded (S.capacity n - j)
      refine ((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)).bind fun a =>
        ih a j).mono (Nat.zero_add _).le
    | inr req =>
      change ((S.counterHandler n bound req j) >>= fun res =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (S.counterHandler n bound)) (cont res.1)).run res.2).IsQueryBounded (S.capacity n - j)
      unfold counterHandler
      by_cases hj : j < S.capacity n
      · simp only [hj, ↓reduceIte]
        have h1 : ProbOracleComp.IsQueryBounded
            (spec := fun _ : Unit × List Bool => List Bool)
            ((fun sig => (encProd encUnary encBits (j, sig), j + 1)) <$>
              (List.take (bound n req.2.length) <$>
                ProbOracleComp.query ((), encProd encUnary encBits (j, req.2)))) 1 :=
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
        exact (h1.bind fun res => ih res.1 (j + 1)).mono (by omega)
      · simp only [hj, ↓reduceIte, pure_bind]
        exact ih [] j

/-- Regardless of how many queries `adversary` issues, `S.counterForger` makes at most
`S.capacity n` external queries to the indexed signing oracle. -/
theorem counterForger_isQueryBounded_capacity (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (adversary : Forger) (n : ℕ) (pk : List Bool) :
    (S.counterForger bound adversary n pk).IsQueryBounded (S.capacity n) := by
  unfold counterForger
  have hrun := isQueryBounded_run_counterHandler S bound n (adversary n pk) 0
  rw [Nat.sub_zero] at hrun
  exact (hrun.bind fun _ => .pure _ 0).mono (by omega)

/-- Every `q`-query counter forger compiles to a `(min q (S.capacity n))`-query indexed forger. -/
theorem counterForger_isQueryBounded (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (adversary : Forger) {n q : ℕ} {pk : List Bool}
    (hq : (adversary n pk).IsQueryBounded q) :
    (S.counterForger bound adversary n pk).IsQueryBounded (min q (S.capacity n)) := by
  by_cases hmin : q ≤ S.capacity n
  · rw [min_eq_left hmin]
    have hhandler : ∀ req (j : ℕ),
        ((S.counterHandler n bound req).run j).IsQueryBounded 1 := by
      intro req j
      unfold counterHandler
      by_cases hj : j < S.capacity n
      · simp only [hj, ↓reduceIte, StateT.run]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query
              (spec := fun _ : Unit × List Bool => List Bool) _))
      · simp only [hj, ↓reduceIte, StateT.run]
        exact .pure _ 1
    have hrun := ProbOracleComp.IsCostBounded.run_interpret hhandler hq 0
    unfold counterForger
    exact (hrun.bind fun _ => .pure _ 0).mono (by omega)
  · rw [min_eq_right (Nat.le_of_not_le hmin)]
    exact S.counterForger_isQueryBounded_capacity bound adversary n pk

theorem withinKeyedQueries_counterForger (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (adversary : Forger) {n q : ℕ}
    (h : WithinKeyedQueries n q adversary) :
    WithinKeyedQueries n (min q (S.capacity n)) (S.counterForger bound adversary) :=
  fun pk => S.counterForger_isQueryBounded bound adversary (h pk)

/-! ### Conditional `SuccWithin` transfer for `counterEufCmaGame` -/

/-- Conditional algebraic step helper for `counterEufCmaGame` (`#5285`, `#11120`): any query-bounded
concrete bound `ε` for `S.indexedEufCmaGame` transfers without loss to `S.counterEufCmaGame`,
shrinking the query budget to `min q (S.capacity n)`. This is an algebraic query-bounded helper; it
does not formalize halting runtime bounds. -/
theorem counterEufCmaGame_succWithin_of_reduction_le (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ)
    (hbound : ∀ n, ∀ x ∈ (ProbComp.eval (S.keyGen n)).support, ∀ j < S.capacity n, ∀ msg,
      ∀ σ ∈ (ProbComp.eval (S.sign x.2 j msg)).support, σ.length ≤ bound n msg.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hsource : Game.SuccWithin
      (fun A n => ProbComp.eval (S.indexedEufCmaGame A n)) WithinKeyedQueries ε) :
    Game.SuccWithin (fun A n => ProbComp.eval (S.counterEufCmaGame A n)) WithinKeyedQueries
      (fun n q => ε n (min q (S.capacity n))) :=
  Game.SuccWithin.mono
    (Game.SuccWithin.of_reduction hsource (S.counterForger bound) (fun n q => min q (S.capacity n))
      (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ hq => S.withinKeyedQueries_counterForger bound _ hq)
      (fun n _ A _ => by
        simpa only [one_mul, add_zero] using
          S.succProbability_counterEufCmaGame_le (hbound n) A))
    fun _ _ => by simp only [one_mul, add_zero, le_rfl]

end IndexedSignatureScheme

end Cslib.Crypto
