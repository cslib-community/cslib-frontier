/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.StateTransition.Randomized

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
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => g i s)
    (Finset.mem_range.mpr i.isLt)) (Finset.sup_le fun i hi => ?_)
  exact Finset.le_sup (f := fun i : Fin (n + 1) => g i s)
    (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)

/-- A constant maximized over a nonempty range is that constant. -/
@[client_simps] theorem finset_sup_range_succ_const (n K : ℕ) :
    ((Finset.range (n + 1)).sup fun _ => K) = K :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ K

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

/-- Every supported outcome is bounded by the path maximum. -/
theorem le_pathMax {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s s' : Memory.State} {a : α}
    (h : (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support) :
    g a s' ≤ pathMax p g s := by
  induction p generalizing s with
  | pure b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact le_rfl
  | liftBind o k ih =>
    rw [RandomizedSpec.run_liftBind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨r, s₁⟩, hstep, hrest⟩ := h
    cases o with
    | inl n =>
      change (r, s₁) ∈ ((ProbComp.unifOracle n).bind fun i => PMF.pure (i, s)).support at hstep
      obtain ⟨_, _, hpure⟩ := (PMF.mem_support_bind_iff _ _ _).mp hstep
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hpure)
      exact (ih r hrest).trans (Finset.le_sup
        (f := fun i : Fin (n + 1) => pathMax (k i) g s₁) (Finset.mem_univ r))
    | inr o =>
      change (r, s₁) ∈ (PMF.pure ((Memory.step s o).2, (Memory.step s o).1)).support at hstep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hstep)
      exact ih _ hrest

/-- The path maximum is the maximum over the support of the run, at any word width. -/
theorem pathMax_le_iff {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s : Memory.State} {K : ℕ} :
    pathMax p g s ≤ K ↔ ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support →
      g a s' ≤ K := by
  refine ⟨fun h a s' hm => (le_pathMax hm).trans h, fun h => ?_⟩
  induction p generalizing s with
  | pure b => exact h b s (by simp)
  | liftBind o k ih =>
    cases o with
    | inl n =>
      refine Finset.sup_le fun i _ => ih i fun a s' hm => h a s' ?_
      rw [RandomizedSpec.run_liftBind, PMF.mem_support_bind_iff]
      refine ⟨(i, s), ?_, hm⟩
      change (i, s) ∈ ((ProbComp.unifOracle n).bind fun i => PMF.pure (i, s)).support
      exact (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨i, by simp [ProbComp.unifOracle], (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    | inr o =>
      refine ih _ fun a s' hm => h a s' ?_
      rw [RandomizedSpec.run_liftBind, PMF.mem_support_bind_iff]
      exact ⟨((Memory.step s o).2, (Memory.step s o).1), (PMF.mem_support_pure_iff _ _).mpr rfl, hm⟩

end Cslib.WordRAM.Realization
