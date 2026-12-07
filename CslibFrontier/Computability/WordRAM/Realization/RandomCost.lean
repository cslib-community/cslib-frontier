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
# Worst-case costs of memory clients with private coins

A memory client with private coins (`ProbOracleComp Memory.Op.Result α`) branches only at its
coins: a memory call has exactly one outcome, `Memory.step`, at every word width. Its coin paths
are therefore a finite tree, and every quantity accumulated along a path has a finite maximum.
`pathCost coin charge p g s` is the maximum, over the paths of `p` from memory `s`, of the
charges along the path (`coin` per coin, `charge` per memory call) plus `g` at the path's answer
and final memory. It is a structural recursion on the client, so it unfolds by `simp` on every
client form, and it is sequential: the cost of `p >>= q` is that of `p` with the cost of `q`
as its final charge (`pathCost_bind`).

Three instances are canonical:

* `randCost p s`: the worst-case memory charge plus one unit per coin. It is the randomized
  `memoryCost`, which it extends (`randCost_liftRight`).
* `randCalls p s`: the worst-case number of coins.
* `pathMax p g s`: the maximum of `g` over the outcomes of `p`. Every path has positive
  probability, so this is exactly the maximum over the support of the client's run at any width
  (`pathMax_le_iff`). Randomized certificates state continuation budgets with it.

## Main definitions

* `Realization.pathCost`, `Realization.pathMax`, `Realization.randCost`, `Realization.randCalls`.
* `Realization.coinWord`: a uniform word from `[0, n]`, the coin form `realize` certifies.

## Main results

* `pathCost_pure`, `pathCost_bind`, `pathCost_map`, `pathCost_coinWord`,
  `pathCost_sample_unifFin_bind`, `pathCost_liftRight`: equations for every client form.
* `le_pathCost_of_mem_support`, `pathMax_le_iff`, `pathMax_le`: the maximum is attained exactly
  over the support of the run.
* `randCost_liftRight`: a lifted deterministic client costs its `memoryCost`.

The functionals are original infrastructure over the existing coin interface and memory
interpreter.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {α β : Type}

/-- A uniform word from `[0, n]`: one coin, read as a natural number. -/
abbrev coinWord (n : ℕ) : ProbOracleComp Memory.Op.Result ℕ :=
  Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n)

/-- The maximum over the coin paths of `p` from `s` of the path's charges plus `g` at its answer
and final memory. A coin costs `coin` and a memory call `o` from `s` costs `charge s o`. -/
def pathCost (coin : ℕ) (charge : Memory.State → Memory.Op → ℕ) :
    ProbOracleComp Memory.Op.Result α → (α → Memory.State → ℕ) → Memory.State → ℕ
  | .pure a, g, s => g a s
  | .liftBind (.inl n) k, g, s =>
    coin + Finset.univ.sup fun i : Fin (n + 1) => pathCost coin charge (k i) g s
  | .liftBind (.inr o) k, g, s =>
    charge s o + pathCost coin charge (k (Memory.step s o).2) g (Memory.step s o).1

/-- The maximum of `g` over the outcomes of `p` from `s`. -/
abbrev pathMax (p : ProbOracleComp Memory.Op.Result α) (g : α → Memory.State → ℕ)
    (s : Memory.State) : ℕ :=
  pathCost 0 (fun _ _ => 0) p g s

/-- The worst-case cost of a client with coins: its memory charge plus one unit per coin, along
its most expensive path. -/
abbrev randCost (p : ProbOracleComp Memory.Op.Result α) (s : Memory.State) : ℕ :=
  pathCost 1 Memory.charge p (fun _ _ => 0) s

/-- The worst-case number of coins of a client. -/
abbrev randCalls (p : ProbOracleComp Memory.Op.Result α) (s : Memory.State) : ℕ :=
  pathCost 1 (fun _ _ => 0) p (fun _ _ => 0) s

variable {c : ℕ} {charge : Memory.State → Memory.Op → ℕ}

@[simp, client_simps] theorem pathCost_pure (a : α) (g : α → Memory.State → ℕ)
    (s : Memory.State) : pathCost c charge (pure a) g s = g a s := rfl

/-- Path costs are sequential: the continuation's cost is the first client's final charge. -/
@[simp, client_simps] theorem pathCost_bind (p : ProbOracleComp Memory.Op.Result α)
    (q : α → ProbOracleComp Memory.Op.Result β) (g : β → Memory.State → ℕ) (s : Memory.State) :
    pathCost c charge (p >>= q) g s =
      pathCost c charge p (fun a => pathCost c charge (q a) g) s := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind o k ih =>
    cases o with
    | inl n => exact congrArg (c + ·) (Finset.sup_congr rfl fun i _ => ih i s)
    | inr o => exact congrArg (charge s o + ·) (ih _ _)

@[simp, client_simps] theorem pathCost_map (f : α → β) (p : ProbOracleComp Memory.Op.Result α)
    (g : β → Memory.State → ℕ) (s : Memory.State) :
    pathCost c charge (f <$> p) g s = pathCost c charge p (fun a => g (f a)) s := by
  rw [← bind_pure_comp, pathCost_bind]
  rfl

/-- A coin costs `c`, followed by the worst continuation. -/
@[simp, client_simps] theorem pathCost_sample_unifFin_bind (n : ℕ)
    (k : Fin (n + 1) → ProbOracleComp Memory.Op.Result α) (g : α → Memory.State → ℕ)
    (s : Memory.State) :
    pathCost c charge (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) g s =
      c + Finset.univ.sup fun i : Fin (n + 1) => pathCost c charge (k i) g s := rfl

@[simp, client_simps] theorem pathCost_sample_unifFin (n : ℕ)
    (g : Fin (n + 1) → Memory.State → ℕ) (s : Memory.State) :
    pathCost c charge (ProbOracleComp.sample (ProbComp.unifFin n)) g s =
      c + Finset.univ.sup fun i : Fin (n + 1) => g i s := rfl

/-- A uniform word from `[0, n]` costs `c`, followed by the worst value of `g`. -/
@[simp, client_simps] theorem pathCost_coinWord (n : ℕ) (g : ℕ → Memory.State → ℕ)
    (s : Memory.State) :
    pathCost c charge (coinWord n) g s = c + (Finset.range (n + 1)).sup fun i => g i s := by
  rw [coinWord, pathCost_map, pathCost_sample_unifFin]
  congr 1
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => g i s)
    (Finset.mem_range.mpr i.isLt)) (Finset.sup_le fun i hi => ?_)
  exact Finset.le_sup (f := fun i : Fin (n + 1) => g i s)
    (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)

/-! The same equations for the three canonical instances, which `rw` does not unfold. -/

@[simp, client_simps] theorem pathMax_bind (p : ProbOracleComp Memory.Op.Result α)
    (q : α → ProbOracleComp Memory.Op.Result β) (g : β → Memory.State → ℕ) (s : Memory.State) :
    pathMax (p >>= q) g s = pathMax p (fun a => pathMax (q a) g) s := pathCost_bind p q g s

@[simp, client_simps] theorem pathMax_map (f : α → β) (p : ProbOracleComp Memory.Op.Result α)
    (g : β → Memory.State → ℕ) (s : Memory.State) :
    pathMax (f <$> p) g s = pathMax p (fun a => g (f a)) s := pathCost_map f p g s

@[simp, client_simps] theorem pathMax_coinWord (n : ℕ) (g : ℕ → Memory.State → ℕ)
    (s : Memory.State) : pathMax (coinWord n) g s = (Finset.range (n + 1)).sup fun i => g i s :=
  (pathCost_coinWord n g s).trans (Nat.zero_add _)

@[simp, client_simps] theorem randCost_pure (a : α) (s : Memory.State) :
    randCost (pure a : ProbOracleComp Memory.Op.Result α) s = 0 := rfl

@[simp, client_simps] theorem randCalls_pure (a : α) (s : Memory.State) :
    randCalls (pure a : ProbOracleComp Memory.Op.Result α) s = 0 := rfl

@[simp, client_simps] theorem randCost_coinWord (n : ℕ) (s : Memory.State) :
    randCost (coinWord n) s = 1 := by
  rw [randCost, pathCost_coinWord]
  simp

@[simp, client_simps] theorem randCalls_coinWord (n : ℕ) (s : Memory.State) :
    randCalls (coinWord n) s = 1 := by
  rw [randCalls, pathCost_coinWord]
  simp

/-- The worst-case cost of a sequence: the first client's paths, each followed by the
continuation's worst case at its outcome. -/
@[client_simps] theorem randCost_bind (p : ProbOracleComp Memory.Op.Result α)
    (q : α → ProbOracleComp Memory.Op.Result β) (s : Memory.State) :
    randCost (p >>= q) s = pathCost 1 Memory.charge p (fun a => randCost (q a)) s :=
  pathCost_bind p q _ s

@[client_simps] theorem randCalls_bind (p : ProbOracleComp Memory.Op.Result α)
    (q : α → ProbOracleComp Memory.Op.Result β) (s : Memory.State) :
    randCalls (p >>= q) s = pathCost 1 (fun _ _ => 0) p (fun a => randCalls (q a)) s :=
  pathCost_bind p q _ s

/-- A zero grade maximized over a finite set is zero. -/
@[simp, client_simps] theorem finset_sup_zero {ι : Type} (t : Finset ι) :
    (t.sup fun _ => (0 : ℕ)) = 0 :=
  Finset.sup_bot t

/-- A constant maximized over a nonempty range is that constant. -/
@[simp, client_simps] theorem finset_sup_range_succ_const (n K : ℕ) :
    ((Finset.range (n + 1)).sup fun _ => K) = K :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ K

/-- A lifted deterministic client follows its one path: the history's charges, then `g` at the
interpreter's answer and final memory. -/
theorem pathCost_liftRight (p : Memory.Prog α) (g : α → Memory.State → ℕ) (s : Memory.State) :
    pathCost c charge (OracleComp.liftRight p) g s =
      (Memory.spec 0).totalCost charge s ((Memory.spec 0).clientHistory s p) +
        g ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p) := by
  induction p generalizing s with
  | pure a => simp [StateTransitionSpec.clientHistory, StateTransitionSpec.clientResult,
      StateTransitionSpec.clientState, StateTransitionSpec.runClient]
  | liftBind o k ih =>
    change charge s o + pathCost c charge (OracleComp.liftRight (k (Memory.step s o).2)) g
      (Memory.step s o).1 = _
    rw [ih]
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.clientResult,
      StateTransitionSpec.clientState, StateTransitionSpec.runClient_liftBind,
      StateTransitionSpec.totalCost_cons, StateTransitionSpec.stepFn]
    omega

@[simp, client_simps] theorem pathMax_liftRight (p : Memory.Prog α) (g : α → Memory.State → ℕ)
    (s : Memory.State) :
    pathMax (OracleComp.liftRight p) g s =
      g ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p) := by
  rw [pathMax, pathCost_liftRight, StateTransitionSpec.totalCost_const, Nat.mul_zero,
    Nat.zero_add]

/-- The worst-case cost of a lifted deterministic client is its memory charge. -/
@[simp, client_simps] theorem randCost_liftRight (p : Memory.Prog α) (s : Memory.State) :
    randCost (OracleComp.liftRight p) s = memoryCost p s := by
  rw [randCost, pathCost_liftRight, Nat.add_zero]
  rfl

/-- A lifted deterministic client draws no coin. -/
@[simp, client_simps] theorem randCalls_liftRight (p : Memory.Prog α) (s : Memory.State) :
    randCalls (OracleComp.liftRight p) s = 0 := by
  rw [randCalls, pathCost_liftRight, StateTransitionSpec.totalCost_const]
  rfl

/-- A constant final charge is attained on every path. -/
@[simp, client_simps] theorem pathMax_const (p : ProbOracleComp Memory.Op.Result α) (K : ℕ)
    (s : Memory.State) : pathMax p (fun _ _ => K) s = K := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind o k ih =>
    cases o with
    | inl n =>
      change 0 + Finset.univ.sup (fun i => pathMax (k i) (fun _ _ => K) s) = K
      simp only [ih, Nat.zero_add]
      exact Finset.sup_const Finset.univ_nonempty K
    | inr o => exact (Nat.zero_add _).trans (ih _ _)

/-- Path costs are monotone in the final charge. -/
theorem pathCost_mono {p : ProbOracleComp Memory.Op.Result α} {g g' : α → Memory.State → ℕ}
    (h : ∀ a s, g a s ≤ g' a s) (s : Memory.State) :
    pathCost c charge p g s ≤ pathCost c charge p g' s := by
  induction p generalizing s with
  | pure a => exact h a s
  | liftBind o k ih =>
    cases o with
    | inl n => exact Nat.add_le_add_left (Finset.sup_mono_fun fun i _ => ih i s) c
    | inr o => exact Nat.add_le_add_left (ih _ _) _

/-- Every outcome of the client's run, at any word width, is reached along a path, and so is
charged at most the path cost. -/
theorem le_pathCost_of_mem_support {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s s' : Memory.State} {a : α}
    (h : (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support) :
    g a s' ≤ pathCost c charge p g s := by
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
      exact (ih r hrest).trans (Nat.le_add_left _ _ |>.trans' (Finset.le_sup
        (f := fun i : Fin (n + 1) => pathCost c charge (k i) g s₁) (Finset.mem_univ r)))
    | inr o =>
      change (r, s₁) ∈ (PMF.pure ((Memory.step s o).2, (Memory.step s o).1)).support at hstep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hstep)
      exact (ih _ hrest).trans (Nat.le_add_left _ _)

/-- The path maximum is the maximum over the support of the run, at any word width. -/
theorem pathMax_le_iff {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {g : α → Memory.State → ℕ} {s : Memory.State} {K : ℕ} :
    pathMax p g s ≤ K ↔ ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support →
      g a s' ≤ K := by
  refine ⟨fun h a s' hm => (le_pathCost_of_mem_support hm).trans h, fun h => ?_⟩
  induction p generalizing s with
  | pure b => exact h b s (by simp)
  | liftBind o k ih =>
    cases o with
    | inl n =>
      refine (Nat.zero_add _).trans_le (Finset.sup_le fun i _ => ih i fun a s' hm => h a s' ?_)
      rw [RandomizedSpec.run_liftBind, PMF.mem_support_bind_iff]
      refine ⟨(i, s), ?_, hm⟩
      change (i, s) ∈ ((ProbComp.unifOracle n).bind fun i => PMF.pure (i, s)).support
      exact (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨i, by simp [ProbComp.unifOracle], (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    | inr o =>
      refine (Nat.zero_add _).trans_le (ih _ fun a s' hm => h a s' ?_)
      rw [RandomizedSpec.run_liftBind, PMF.mem_support_bind_iff]
      exact ⟨((Memory.step s o).2, (Memory.step s o).1), (PMF.mem_support_pure_iff _ _).mpr rfl, hm⟩

/-- A bound on every outcome bounds the path maximum. -/
theorem pathMax_le {p : ProbOracleComp Memory.Op.Result α} {g : α → Memory.State → ℕ}
    {s : Memory.State} {K : ℕ} (h : ∀ a s', (a, s') ∈
      ((Memory.spec 0).toRandomized.withCoins.run p s).support → g a s' ≤ K) :
    pathMax p g s ≤ K :=
  pathMax_le_iff.mpr h

/-- Every outcome is bounded by the path maximum. -/
theorem le_pathMax {w : ℕ} {p : ProbOracleComp Memory.Op.Result α} {g : α → Memory.State → ℕ}
    {s s' : Memory.State} {a : α}
    (h : (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support) :
    g a s' ≤ pathMax p g s :=
  le_pathCost_of_mem_support h

end Cslib.WordRAM.Realization
