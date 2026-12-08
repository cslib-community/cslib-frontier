/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Memory.Spec
public import CslibFrontier.DataStructure.StateTransition.Randomized
import Mathlib.Data.Fintype.Fin

/-!
# Continuation bounds for memory clients with private coins

`pathMax p g s` maximizes a continuation grade over the supported outcomes of `p` from `s`.
It branches at each coin and follows the unique interpreter outcome at each memory operation.

## Main results

* `pathMax_le_iff`: a bound on the maximum is equivalent to a bound at every supported outcome.
* `le_pathMax`: each supported outcome is bounded by the maximum.
* `pathMax_coinWord`: sampling a word reduces the maximum to a supremum over its range.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {α : Type}

/-- A uniform word from `[0, n]`: one coin, read as a natural number. -/
abbrev coinWord (n : ℕ) : ProbOracleComp Memory.Op.Result ℕ :=
  Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n)

/-- The maximum of `g` over the outcomes of `p` from `s`. -/
def pathMax : ProbOracleComp Memory.Op.Result α →
    (α → Memory.State → ℕ) → Memory.State → ℕ
  | .pure a, g, s => g a s
  | .liftBind (.inl n) k, g, s => Finset.univ.sup fun i : Fin (n + 1) => pathMax (k i) g s
  | .liftBind (.inr o) k, g, s => pathMax (k (Memory.step s o).2) g (Memory.step s o).1

/-- A uniform word maximizes the grade over its range, leaving memory unchanged. -/
@[client_simps] theorem pathMax_coinWord (n : ℕ) (g : ℕ → Memory.State → ℕ)
    (s : Memory.State) : pathMax (coinWord n) g s = (Finset.range (n + 1)).sup fun i => g i s := by
  change (Finset.univ.sup fun i : Fin (n + 1) => g i s) = _
  exact Finset.sup_fin_univ (fun i => g i s)

/-- A constant maximized over a nonempty range is that constant. -/
@[client_simps] theorem finset_sup_range_succ_const (n K : ℕ) :
    ((Finset.range (n + 1)).sup fun _ => K) = K :=
  Finset.sup_const Finset.nonempty_range_add_one K

/-- A constant final charge is attained on every path. -/
@[simp, client_simps] theorem pathMax_const (p : ProbOracleComp Memory.Op.Result α) (K : ℕ)
    (s : Memory.State) : pathMax p (fun _ _ => K) s = K := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind o k ih =>
    cases o with
    | inl n =>
      change (Finset.univ.sup fun i => pathMax (k i) (fun _ _ => K) s) = K
      simp only [ih]
      exact Finset.sup_const Finset.univ_nonempty K
    | inr o => exact ih _ _

/-- The path maximum is the maximum over the support of the run, at any word width. -/
theorem pathMax_le_iff {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s : Memory.State} {K : ℕ} :
    pathMax p g s ≤ K ↔ ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support →
      g a s' ≤ K := by
  induction p generalizing s with
  | pure b =>
    change g b s ≤ K ↔ ∀ a t, (a, t) ∈ (PMF.pure (b, s)).support → g a t ≤ K
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq]
    exact ⟨fun h a t ⟨ha, ht⟩ => ha.symm ▸ ht.symm ▸ h, fun h => h b s ⟨rfl, rfl⟩⟩
  | liftBind o k ih =>
    cases o with
    | inl n =>
      have hm (a : α) (t : Memory.State) :
          (a, t) ∈ ((Memory.spec w).toRandomized.withCoins.run (.liftBind (.inl n) k) s).support ↔
            ∃ i : Fin (n + 1), (a, t) ∈ ((Memory.spec w).toRandomized.withCoins.run
              (k i) s).support := by
        rw [RandomizedSpec.run_liftBind, RandomizedSpec.withCoins_law_inl, PMF.bind_map,
          PMF.mem_support_bind_iff]
        simp [ProbComp.unifOracle]
      simp only [pathMax, Finset.sup_le_iff, Finset.mem_univ, true_implies, ih, hm]
      exact ⟨fun h a t ⟨i, hi⟩ => h i a t hi, fun h i a t hi => h a t ⟨i, hi⟩⟩
    | inr o =>
      change pathMax (k (Memory.step s o).2) g (Memory.step s o).1 ≤ K ↔ _
      rw [ih]
      have h := StateTransitionSpec.run_withCoins_query_bind (D := Memory.spec w) o k s
      exact iff_of_eq (congrArg (fun law => ∀ a t, (a, t) ∈ law.support → g a t ≤ K) h.symm)

/-- Every supported outcome is bounded by the path maximum. -/
theorem le_pathMax {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s s' : Memory.State} {a : α}
    (h : (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support) :
    g a s' ≤ pathMax p g s :=
  (pathMax_le_iff.mp le_rfl) a s' h

end Cslib.WordRAM.Realization
