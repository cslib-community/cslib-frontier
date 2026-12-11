/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.BindFailure
import Mathlib.Tactic.Ring

/-!
# Quadratic bad-event union bounds

When each oracle call of cost `c = cost q` from a good state `s` turns bad with probability at most
`c * (2 * size s + c) * δ` and increases `size` by at most `c` on good transitions, summing over
an adaptive `cost`-bounded program with total budget `Q` yields a bad-state probability bound of at
most `Q * (2 * size s + Q) * δ` (`toOuterMeasure_bad_quad_le`), corresponding to `∑ (2t + 1) = Q²`
from `size s = 0`. A sequential `List.foldlM` version (`foldlM_toOuterMeasure_bad_quad_le`) handles
deterministic iteration over bounded-cost steps without duplicating the induction.

## Main results

* `Cslib.OracleComp.toOuterMeasure_bad_quad_le`: quadratic bad-event accumulation over an adaptive
  `OracleComp`.
* `Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le`: quadratic bad-event accumulation over a
  monadic list fold `List.foldlM`.
-/

public section

namespace Cslib.OracleComp

open scoped ENNReal

/-- **Quadratic bad-event accumulation**: if each call `q` of cost `c = cost q` from a good state
`s` (`¬bad s`) turns bad with probability at most `c * (2 * size s + c) * δ` and increases `size`
by at most `c` on good supported transitions, then a `cost`-bounded program with budget `Q` reaches
a bad state with probability at most `Q * (2 * size s + Q) * δ`. -/
theorem toOuterMeasure_bad_quad_le {ι σ α : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost : ι → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤ (cost q * (2 * size s + cost q) : ℕ) * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost q)
    {program : OracleComp spec α} {Q : ℕ} (hQ : IsCostBounded cost program Q)
    {s : σ} (hs : ¬bad s) :
    ((interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (Q * (2 * size s + Q) : ℕ) * δ := by
  induction hQ generalizing s with
  | pure a Q =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (a, s) ∉ {x : α × σ | bad x.2} from hs)]
    exact zero_le
  | liftBind q cont a _ ih =>
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    set M : ℕ := a * (2 * (size s + cost q) + a)
    have halg : cost q * (2 * size s + cost q) + M =
        (a + cost q) * (2 * size s + (a + cost q)) := by
      dsimp only [M]
      ring
    calc
      ((handler q s).bind fun y => (interpret handler (cont y.1)).run y.2).toOuterMeasure
            {x | bad x.2}
          ≤ (handler q s).toOuterMeasure {x | bad x.2} + (M : ℝ≥0∞) * δ :=
            Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
              (ih y.1 hy).trans (by
                simp only [M]
                gcongr
                exact hgrow q s hs y hmem hy)
      _ ≤ (cost q * (2 * size s + cost q) : ℕ) * δ + (M : ℝ≥0∞) * δ :=
            add_le_add (hstep q s hs) le_rfl
      _ = ((a + cost q) * (2 * size s + (a + cost q)) : ℕ) * δ := by
            rw [← add_mul, ← Nat.cast_add, halg]

private def seqQueries {α : Type} : List α → OracleComp (fun _ : α => Unit) Unit
  | [] => pure ()
  | a :: xs => OracleComp.query a >>= fun _ => seqQueries xs

private theorem isCostBounded_seqQueries {α : Type} (cost : α → ℕ) (xs : List α) :
    IsCostBounded cost (seqQueries xs) (xs.map cost).sum := by
  induction xs with
  | nil => exact .pure () 0
  | cons a xs ih =>
    simpa only [seqQueries, List.map_cons, List.sum_cons, Nat.add_comm] using
      (IsCostBounded.query a).bind fun _ => ih

private theorem interpret_seqQueries_eq_foldlM {α β σ : Type}
    (step : β → α → StateT σ PMF β) (xs : List α) (acc : β) (s : σ) :
    ((interpret (m := StateT (β × σ) PMF)
        (fun a (p : β × σ) => ((step p.1 a).run p.2).map ((), ·))
        (seqQueries xs)).run (acc, s)) =
      ((xs.foldlM step acc).run s).map ((), ·) := by
  induction xs generalizing acc s with
  | nil =>
    simp [seqQueries, StateT.run_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
  | cons a xs ih =>
    simp only [seqQueries, run_interpret_bind, run_interpret_query, List.foldlM_cons,
      StateT.run_bind, Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    exact ih y.1 y.2

/-- **Sequential quadratic bad-event accumulation** over `List.foldlM`: if each step `step acc a`
from a good state `s` (`¬bad s`) turns bad with probability at most `cost a * (2 * size s + cost a)
* δ` and raises `size` by at most `cost a` on good supported transitions, then executing `xs` via
`xs.foldlM step acc` reaches a bad state with probability at most
`((xs.map cost).sum * (2 * size s + (xs.map cost).sum)) * δ`. -/
theorem foldlM_toOuterMeasure_bad_quad_le {α β σ : Type}
    (step : β → α → StateT σ PMF β) (bad : σ → Prop)
    (cost : α → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ acc a s, ¬bad s →
      (step acc a s).toOuterMeasure {x | bad x.2} ≤ (cost a * (2 * size s + cost a) : ℕ) * δ)
    (hgrow : ∀ acc a s, ¬bad s → ∀ x ∈ (step acc a s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost a)
    (xs : List α) (acc : β) (s : σ) (hs : ¬bad s) :
    ((xs.foldlM step acc).run s).toOuterMeasure {x | bad x.2} ≤
      ((xs.map cost).sum * (2 * size s + (xs.map cost).sum) : ℕ) * δ := by
  have hquad := toOuterMeasure_bad_quad_le
    (handler := (fun a (p : β × σ) => ((step p.1 a).run p.2).map ((), ·) :
      (a : α) → StateT (β × σ) PMF Unit))
    (bad := fun p : β × σ => bad p.2)
    cost (fun p : β × σ => size p.2) δ
    (fun a p hp => by
      rw [PMF.toOuterMeasure_map_apply]
      exact hstep p.1 a p.2 hp)
    (fun a p hp x hx hxbad => by
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hgrow p.1 a p.2 hp y hy hxbad)
    (isCostBounded_seqQueries cost xs) (s := (acc, s)) hs
  rwa [interpret_seqQueries_eq_foldlM, PMF.toOuterMeasure_map_apply] at hquad

end Cslib.OracleComp
