/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.IndexedSignature.Counter
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete query-bounded security for counter indexed signatures

This module layers concrete `Game.WithinAllQueries` query-budget accounting over
`CslibFrontier.Crypto.Computational.IndexedSignature.Counter`:

* **Counter query accounting (`counterForger_isQueryBounded`,
  `counterForger_isQueryBounded_capacity`, `withinAllQueries_counterForger`)**: `counterForger`
  makes at most `S.capacity n` external queries regardless of how many queries the adversary issues,
  and maps every `q`-query forger to a `min q (S.capacity n)`-query indexed forger.
* **Potential-bounded handler helper (`isQueryBounded_run_interpret_of_potential`)**: reusable
  induction principle for stateful handlers whose per-step query cost is bounded by the drop in a
  state potential.

Note: `doubleHandler`, `doubleForgerAt`, and `doubleForger` in
`CslibFrontier.Crypto.Computational.IndexedSignature.Double` are not marked `@[expose]`, so
query accounting for `doubleForger` is left out rather than adding `import all`.

## Main results

* `Cslib.Crypto.IndexedSignatureScheme.isQueryBounded_run_interpret_of_potential`: general
  potential-bounded query accounting for stateful `ProbOracleComp` handlers.
* `Cslib.Crypto.IndexedSignatureScheme.counterForger_isQueryBounded_capacity`: unconditional
  `S.capacity n` external-query bound for `counterForger`.
* `Cslib.Crypto.IndexedSignatureScheme.counterForger_isQueryBounded`,
  `Cslib.Crypto.IndexedSignatureScheme.withinAllQueries_counterForger`: exact
  `min q (S.capacity n)` query bound for `counterForger`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 14.6.4.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace IndexedSignatureScheme

/-! ### Potential-bounded handler helper and query-count bounds for `counterForger` -/

/-- Any stateful handler that preserves a state potential `rem : σ → ℕ` at each step (charging any
external queries emitted by `handler q s` against the drop in `rem`) yields a `rem s`-query-bounded
execution on every `ProbOracleComp`. -/
theorem isQueryBounded_run_interpret_of_potential {Query Query' α σ : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    {handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)}
    (rem : σ → ℕ)
    (hstep : ∀ {γ : Type} (q : Query) (s : σ) (k : spec q × σ → ProbOracleComp spec' γ),
      (∀ res, (k res).IsQueryBounded (rem res.2)) →
      ((handler q s) >>= k).IsQueryBounded (rem s))
    (prog : ProbOracleComp spec α) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        handler)
      prog).run s).IsQueryBounded (rem s) := by
  induction prog generalizing s with
  | pure a => exact .pure (a, s) (rem s)
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            handler) (cont a)).run s).IsQueryBounded (rem s)
      refine ((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)).bind fun a =>
        ih a s).mono (Nat.zero_add _).le
    | inr req =>
      exact hstep req s
        (fun res => (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            handler) (cont res.1)).run res.2)
        (fun res => ih res.1 res.2)

private theorem isQueryBounded_counterHandler_step
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (req : Unit × List Bool) (j : ℕ) :
    ProbOracleComp.IsQueryBounded
      (spec := fun _ : Unit × List Bool => List Bool)
      ((fun sig => (encProd encUnary encBits (j, sig), j + 1)) <$>
        (List.take (bound n req.2.length) <$>
          ProbOracleComp.query ((), encProd encUnary encBits (j, req.2)))) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

private theorem isQueryBounded_run_counterHandler (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) {α : Type} (prog : WordOracleComp Unit α) (j : ℕ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (S.counterHandler n bound)) prog).run j).IsQueryBounded (S.capacity n - j) := by
  refine isQueryBounded_run_interpret_of_potential (fun j => S.capacity n - j)
    (fun req j k hk => ?_) prog j
  unfold counterHandler
  by_cases hj : j < S.capacity n
  · simp only [hj, ↓reduceIte]
    have hq : ProbOracleComp.IsQueryBounded
        (spec := fun _ : Unit × List Bool => List Bool)
        (List.take (bound n req.2.length) <$>
          ProbOracleComp.query ((), encProd encUnary encBits (j, req.2))) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    rw [← bind_pure_comp, bind_assoc]
    simp only [pure_bind]
    have hsub : 1 + (S.capacity n - (j + 1)) = S.capacity n - j := by omega
    exact (hq.bind fun sig => hk (encProd encUnary encBits (j, sig), j + 1)).mono hsub.le
  · simp only [hj, ↓reduceIte, pure_bind]
    exact hk ([], j)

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
        exact isQueryBounded_counterHandler_step bound n req j
      · simp only [hj, ↓reduceIte, StateT.run]
        exact .pure _ 1
    have hrun := ProbOracleComp.IsCostBounded.run_interpret hhandler hq 0
    unfold counterForger
    exact (hrun.bind fun _ => .pure _ 0).mono (by omega)
  · rw [min_eq_right (Nat.le_of_not_le hmin)]
    exact S.counterForger_isQueryBounded_capacity bound adversary n pk

/-- `counterForger` preserves `Game.WithinAllQueries` while tightening the query budget to
`min q (S.capacity n)`. -/
theorem withinAllQueries_counterForger (S : IndexedSignatureScheme)
    (bound : ℕ → ℕ → ℕ) (adversary : Forger) {n q : ℕ}
    (h : Game.WithinAllQueries n q adversary) :
    Game.WithinAllQueries n (min q (S.capacity n)) (S.counterForger bound adversary) :=
  fun pk => S.counterForger_isQueryBounded bound adversary (h pk)

end IndexedSignatureScheme

end Cslib.Crypto
