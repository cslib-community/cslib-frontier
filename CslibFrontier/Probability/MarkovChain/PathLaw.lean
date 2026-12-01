/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Stationary paths of a finite Markov chain

The law `Cslib.Probability.MarkovChain.pathLaw π P n` of the first `n + 1` states of the chain with
kernel `P` started from `π`: append one step of `P` at a time. When `π` is stationary, every state
of the path has law `π` (`Cslib.Probability.MarkovChain.pathLaw_map_eval`), and paths restrict to
shorter paths (`Cslib.Probability.MarkovChain.pathLaw_map_init`).

The *block entropy* of a labeling `L` is the entropy of the labels of a path
(`Cslib.Probability.MarkovChain.blockEntropy`); the entropy rate of
[OpenAI2026HamiltonianPermanent, Section 5] is its growth rate.

## Main definitions

* `Cslib.Probability.MarkovChain.pathLaw`, `Cslib.Probability.MarkovChain.blockEntropy`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 5][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Probability.MarkovChain

variable {V : Type*}

/-- The law of the first `n + 1` states of the chain with kernel `P` started from `π`. -/
@[expose] noncomputable def pathLaw (π : PMF V) (P : V → PMF V) : (n : ℕ) → PMF (Fin (n + 1) → V)
  | 0 => π.map fun v _ => v
  | n + 1 => (pathLaw π P n).bind fun y => (P (y (Fin.last n))).map (Fin.snoc y)

theorem pathLaw_succ (π : PMF V) (P : V → PMF V) (n : ℕ) :
    pathLaw π P (n + 1) = (pathLaw π P n).bind fun y => (P (y (Fin.last n))).map (Fin.snoc y) :=
  rfl

/-- **Paths restrict to shorter paths.** -/
theorem pathLaw_map_init (π : PMF V) (P : V → PMF V) (n : ℕ) :
    (pathLaw π P (n + 1)).map Fin.init = pathLaw π P n := by
  rw [pathLaw_succ, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (pathLaw π P n)]
  congr 1
  funext y
  rw [PMF.map_comp]
  simp only [Function.comp_def, Fin.init_snoc]
  exact PMF.map_const _ _

/-- **The last state of a stationary path has law `π`.** -/
theorem pathLaw_map_last (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (n : ℕ) :
    (pathLaw π P n).map (fun y => y (Fin.last n)) = π := by
  induction n with
  | zero =>
    rw [pathLaw, PMF.map_comp]
    exact PMF.map_id π
  | succ n ih =>
    rw [pathLaw_succ, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
    conv_rhs => rw [← hP, ← ih]
    rw [PMF.bind_map]
    congr 1
    funext y
    exact PMF.map_id _

/-- **Every state of a stationary path has law `π`.** -/
theorem pathLaw_map_eval (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (n : ℕ)
    (i : Fin (n + 1)) : (pathLaw π P n).map (fun y => y i) = π := by
  induction n with
  | zero =>
    rw [pathLaw, PMF.map_comp]
    exact PMF.map_id π
  | succ n ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · calc (pathLaw π P (n + 1)).map (fun y => y j.castSucc)
          = ((pathLaw π P (n + 1)).map Fin.init).map (fun y => y j) := by
            rw [PMF.map_comp]; rfl
        _ = π := by rw [pathLaw_map_init]; exact ih j
    · exact pathLaw_map_last π P hP (n + 1)

variable {Lab : Type*}

/-- The *block entropy*: the entropy of the labels of the first `n + 1` states. -/
@[expose] noncomputable def blockEntropy [Finite Lab] (π : PMF V) (P : V → PMF V)
    (L : V → Lab) (n : ℕ) : ℝ :=
  Cslib.Probability.PMF.entropy ((pathLaw π P n).map fun y i => L (y i))

/-! ### Paths inside a fixed horizon -/

section Horizon

variable (T : ℕ)

/-- The index `min n T` of `Fin (T + 1)`. -/
@[expose] def idx (n : ℕ) : Fin (T + 1) := ⟨min n T, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- A path of length `n + 1` inside the horizon `T`: entries beyond `n` repeat the first. -/
@[expose] def embedPath {n : ℕ} (y : Fin (n + 1) → V) : Fin (T + 1) → V :=
  fun k => if h : k.val ≤ n then y ⟨k.val, Nat.lt_succ_of_le h⟩ else y 0

/-- The law of a cell's history after `n` moves, inside the horizon `T`. -/
@[expose] noncomputable def cellLaw (π : PMF V) (P : V → PMF V) (n : ℕ) : PMF (Fin (T + 1) → V) :=
  (pathLaw π P n).map (embedPath T)

theorem embedPath_idx {n : ℕ} (hn : n ≤ T) (y : Fin (n + 1) → V) :
    embedPath T y (idx T n) = y (Fin.last n) := by
  simp [embedPath, idx, min_eq_left hn, Fin.last]

theorem embedPath_snoc {n : ℕ} (hn : n + 1 ≤ T) (y : Fin (n + 1) → V) (v : V) :
    embedPath T (Fin.snoc y v : Fin (n + 2) → V) =
      Function.update (embedPath T y) (idx T (n + 1)) v := by
  funext k
  by_cases hk : k = idx T (n + 1)
  · subst hk
    simp only [Function.update_self, embedPath, idx, min_eq_left hn]
    rw [dite_eq_left le_rfl]
    have : (⟨n + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [this, Fin.snoc_last]
  · rw [Function.update_of_ne hk]
    have hk' : k.val ≠ n + 1 := fun h => hk (Fin.ext (by simp [idx, min_eq_left hn, h]))
    simp only [embedPath]
    by_cases hkn : k.val ≤ n
    · rw [dite_eq_left (by omega), dite_eq_left hkn]
      have : (⟨k.val, by omega⟩ : Fin (n + 2)) =
          (⟨k.val, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    · rw [dite_eq_right (by omega), dite_eq_right hkn]
      have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]

/-- **One move of a cell**: the history after `n + 1` moves is the history after `n` moves with
entry `n + 1` drawn by `P` from entry `n`. -/
theorem cellLaw_succ (π : PMF V) (P : V → PMF V) {n : ℕ} (hn : n + 1 ≤ T) :
    cellLaw T π P (n + 1) = (cellLaw T π P n).bind fun H =>
      (P (H (idx T n))).map fun v => Function.update H (idx T (n + 1)) v := by
  rw [cellLaw, pathLaw_succ, PMF.map_bind, cellLaw, PMF.bind_map]
  congr 1
  funext y
  simp only [Function.comp_apply, PMF.map_comp, embedPath_idx T (Nat.le_of_succ_le hn)]
  congr 1
  funext v
  exact embedPath_snoc T hn y v

end Horizon

end Cslib.Probability.MarkovChain
