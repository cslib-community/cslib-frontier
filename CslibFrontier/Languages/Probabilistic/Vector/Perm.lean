/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Vector
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reindexing and Permutation Invariance for `OracleComp.pi`

Evaluating a dependent tuple of closed probabilistic programs `ProbComp.eval (OracleComp.pi p)` is
invariant under pulling out one coordinate (`eval_pi_succAbove`) and arbitrary equivalences
`Fin m₁ ≃ Fin m₂` (`eval_pi_fin_equiv`), together with index-map substitution (`eval_pi_subst`).

## Main results

* `Cslib.ProbComp.eval_pi_succAbove`: pull coordinate `j` out before the remaining `j.succAbove`
  coordinates.
* `Cslib.ProbComp.eval_replicateFin_insertNth`: sample one coordinate of a homogeneous tuple
  first and insert it into the remaining tuple.
* `Cslib.ProbComp.eval_pi_fin_equiv`: invariance of `ProbComp.eval (OracleComp.pi p)` under
  arbitrary equivalences `e : Fin m₁ ≃ Fin m₂`.
* `Cslib.ProbComp.eval_pi_subst`: transport `ProbComp.eval (OracleComp.pi fun k => f (g₁ k))`
  along a function equality `g₁ = g₂`.
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability

private theorem eval_pi_succAbove_step {n : ℕ} {α : Fin (n + 2) → Type}
    (p : (i : Fin (n + 2)) → ProbComp (α i)) (k : Fin (n + 1))
    (ih : (eval (OracleComp.pi fun i : Fin (n + 1) => p i.succ)).map
        (fun rest => (rest k, fun i => rest (k.succAbove i))) =
      (p k.succ).eval.bind fun x =>
        (eval (OracleComp.pi fun i => p (k.succAbove i).succ)).map fun rest => (x, rest))
    (f : Fin (n + 1) → Fin (n + 2)) (hf : f = Fin.cons 0 (fun i => (k.succAbove i).succ)) :
    (eval (OracleComp.pi p)).map (fun v => (v k.succ, fun i => v (f i))) =
      (p k.succ).eval.bind fun x =>
        (eval (OracleComp.pi fun i => p (f i))).map fun rest => (x, rest) := by
  subst hf
  let g : Fin (n + 1) → Fin (n + 2) := Fin.cons 0 (fun i => (k.succAbove i).succ)
  have hrhs : ((p k.succ).eval.bind fun x =>
        (eval (OracleComp.pi fun i => p (g i))).map fun rest => (x, rest)) =
      (p k.succ).eval.bind fun x => (p 0).eval.bind fun a =>
        (eval (OracleComp.pi fun i => p (k.succAbove i).succ)).map fun rest =>
          (x, Fin.cons (α := fun i => α (g i)) a rest) :=
    congrArg (p k.succ).eval.bind (funext fun x => by
      rw [OracleComp.pi_succ, eval_bind, PMF.map_bind]
      exact congrArg (p 0).eval.bind (funext fun a => by
        simp only [eval_map, PMF.map_comp, Function.comp_def]; rfl))
  rw [hrhs, OracleComp.pi_succ]
  simp only [eval_bind, eval_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, Fin.cons_succ]
  rw [PMF.bind_comm (p k.succ).eval (p 0).eval]
  refine congrArg (p 0).eval.bind (funext fun x₀ => ?_)
  have hmap := congrArg
    (PMF.map fun yr => (yr.1, Fin.cons (α := fun i => α (g i)) x₀ yr.2)) ih
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hmap
  have hfn :
      (fun (rest : (i : Fin (n + 1)) → α i.succ) =>
        ((Fin.cons x₀ rest) k.succ, fun i => (Fin.cons x₀ rest) (g i))) =
      (fun (rest : (i : Fin (n + 1)) → α i.succ) =>
        (rest k, Fin.cons (α := fun i => α (g i)) x₀ fun i => rest (k.succAbove i))) :=
    funext fun _ => Prod.ext rfl (funext (Fin.cases rfl fun _ => rfl))
  exact (congrArg (PMF.map · (eval (OracleComp.pi fun i => p i.succ))) hfn).trans hmap

/-- Pull coordinate `j` of `OracleComp.pi p` out before the remaining `j.succAbove` coordinates. -/
theorem eval_pi_succAbove {n : ℕ} {α : Fin (n + 1) → Type}
    (p : (i : Fin (n + 1)) → ProbComp (α i)) (j : Fin (n + 1)) :
    (eval (OracleComp.pi p)).map (fun v => (v j, fun i => v (j.succAbove i))) =
      (p j).eval.bind fun x =>
        (eval (OracleComp.pi fun i => p (j.succAbove i))).map fun rest => (x, rest) := by
  induction n with
  | zero =>
    rw [Fin.eq_zero j, OracleComp.pi_succ, OracleComp.pi_zero, OracleComp.pi_zero]
    simp only [eval_bind, eval_map, eval_pure, PMF.map_bind, PMF.pure_map, Fin.cons_zero]
    exact congrArg (p 0).eval.bind (funext fun _ =>
      congrArg PMF.pure (Prod.ext rfl (funext fun i => Fin.elim0 i)))
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rw [OracleComp.pi_succ]
      simp only [eval_bind, eval_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Fin.cons_zero]
      refine congrArg (p 0).eval.bind (funext fun _ => congrArg (PMF.map · _) (funext fun _ =>
        Prod.ext rfl (funext fun _ => by simp only [Fin.succAbove_zero, Fin.cons_succ])))
    · have hf : k.succ.succAbove = Fin.cons 0 (fun i => (k.succAbove i).succ) :=
        funext (Fin.cases rfl (fun i => by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
            Nat.succ_lt_succ_iff, Fin.cons_succ]; split_ifs <;> rfl))
      exact eval_pi_succAbove_step p k (ih (fun i => p i.succ) k) k.succ.succAbove hf

/-- Sample any coordinate of a homogeneous finite tuple first, then sample and insert
the remaining coordinates indexed by its `succAbove` map. -/
theorem eval_replicateFin_insertNth {α : Type} {count : ℕ}
    (slot : Fin (count + 1)) (sample : ProbComp α) :
    ProbComp.eval (OracleComp.replicateFin (count + 1) sample) =
      sample.eval.bind fun k =>
        (ProbComp.eval (OracleComp.replicateFin count sample)).map (slot.insertNth k) := by
  have h := congrArg (PMF.map fun p : α × (Fin count → α) =>
      slot.insertNth (α := fun _ => α) p.1 p.2)
    (ProbComp.eval_pi_succAbove (fun _ => sample) slot)
  have hinsert : (fun keys : Fin (count + 1) → α =>
      slot.insertNth (keys slot) (fun i => keys (slot.succAbove i))) = id :=
    funext (Fin.insertNth_self_removeNth slot)
  simpa only [PMF.map_comp, Function.comp_def, PMF.map_bind, ← OracleComp.replicateFin_eq_pi,
    hinsert, PMF.map_id] using h

private theorem eval_pi_fin_equiv_succ_aux {n : ℕ} {α : Fin (n + 1) → Type}
    (p : (i : Fin (n + 1)) → ProbComp (α i)) (σ : Equiv.Perm (Fin (n + 1)))
    (g : Fin n → Fin (n + 1)) (hg : g = fun i => σ i.succ) (x : α (σ 0)) :
    (eval (OracleComp.pi fun i => p (g i))).map
        (fun w => Fin.cons (α := fun i => α (σ i)) x fun i =>
          cast (congrArg α (congrFun hg i)) (w i)) =
      (eval (OracleComp.pi fun i => p (σ i.succ))).map (Fin.cons x) := by
  subst hg; rfl

private theorem eval_pi_fin_perm {n : ℕ} {α : Fin n → Type}
    (p : (i : Fin n) → ProbComp (α i)) (σ : Equiv.Perm (Fin n)) :
    (eval (OracleComp.pi p)).map (fun v i => v (σ i)) =
      eval (OracleComp.pi fun i => p (σ i)) := by
  induction n with
  | zero =>
    rw [OracleComp.pi_zero, OracleComp.pi_zero, eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ n ih =>
    let τ : Equiv.Perm (Fin n) :=
      ((finSuccAboveEquiv 0).trans
        (Equiv.subtypeEquiv (p := (· ≠ 0)) (q := (· ≠ σ 0)) σ
          fun _ => σ.injective.ne_iff.symm)).trans
        (finSuccAboveEquiv (σ 0)).symm
    have hτ : (fun i : Fin n => (σ 0).succAbove (τ i)) = fun i => σ i.succ := funext fun i => by
      simpa only [τ, Equiv.trans_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
        Equiv.subtypeEquiv_apply] using
        congrArg Subtype.val ((finSuccAboveEquiv (σ 0)).apply_symm_apply
          ((Equiv.subtypeEquiv (p := (· ≠ 0)) (q := (· ≠ σ 0)) σ
            fun _ => σ.injective.ne_iff.symm) (finSuccAboveEquiv 0 i)))
    have hcons : (eval (OracleComp.pi p)).map (fun v i => v (σ i)) =
        ((eval (OracleComp.pi p)).map
          (fun v => (v (σ 0), fun i => v ((σ 0).succAbove i)))).map
          (fun xr => Fin.cons (α := fun i => α (σ i)) xr.1 (fun i =>
            cast (congrArg α (congrFun hτ i)) (xr.2 (τ i)))) := by
      rw [PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => funext (Fin.cases rfl fun i => by
        simp only [Function.comp_apply, Fin.cons_succ]
        exact ((fun {x} (h : x = σ i.succ) =>
          show cast (congrArg α h) (v x) = v (σ i.succ) by subst h; rfl)
            (congrFun hτ i)).symm))
    rw [hcons, eval_pi_succAbove p (σ 0), PMF.map_bind, OracleComp.pi_succ, eval_bind]
    simp only [eval_map]
    refine congrArg (p (σ 0)).eval.bind (funext fun x => ?_)
    rw [PMF.map_comp]
    have hmap := congrArg (PMF.map fun w => Fin.cons (α := fun i => α (σ i)) x fun i =>
      cast (congrArg α (congrFun hτ i)) (w i)) (ih (fun i => p ((σ 0).succAbove i)) τ)
    simp only [PMF.map_comp, Function.comp_def] at hmap ⊢
    rw [hmap]
    exact eval_pi_fin_equiv_succ_aux p σ _ hτ x

/-- Reindexing the coordinates of `OracleComp.pi p` along any equivalence `e : Fin m₁ ≃ Fin m₂`
induces `eval (OracleComp.pi fun i => p (e i))`. -/
theorem eval_pi_fin_equiv {m₁ m₂ : ℕ} {α : Fin m₂ → Type}
    (p : (j : Fin m₂) → ProbComp (α j)) (e : Fin m₁ ≃ Fin m₂) :
    (eval (OracleComp.pi p)).map (fun v i => v (e i)) =
      eval (OracleComp.pi fun i => p (e i)) := by
  obtain rfl : m₁ = m₂ := Fin.equiv_iff_eq.mp ⟨e⟩
  exact eval_pi_fin_perm p e

/-- Transport `ProbComp.eval (OracleComp.pi fun k => f (g₁ k))` along a function equality of
index maps `h : g₁ = g₂`. -/
theorem eval_pi_subst {n : ℕ} {α : Type*} {β : α → Type} (f : (a : α) → ProbComp (β a))
    {g₁ g₂ : Fin n → α} (h : g₁ = g₂) :
    (eval (OracleComp.pi fun k => f (g₁ k))).map
        (fun vec (j : Fin n) => cast (congrArg β (congrFun h j)) (vec j)) =
      eval (OracleComp.pi fun k => f (g₂ k)) := by
  subst h; exact PMF.map_id _

end Cslib.ProbComp
