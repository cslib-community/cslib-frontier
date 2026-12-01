/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Accounting

/-!
# Tests for the accounting of the certificate procedure

On a triangle on vertices `0, 1, 2` with a self-loop `3` at `2` (`n = 3, m = 4`, weighted by edge
index), with `γ = 1` and `pure (msf ends w S)` as the exact minimum spanning forest call:

* With the trivial schedule and estimator, both hypotheses of Lemma 3.1 as formalized hold: the
  estimator makes no comparison (hypothesis (ii) with `B = 0`), and every call has at most
  `4 m / t` errors (hypothesis (i) with `A = 0`), since only the root has edges and its `t` is `1`.
  So `Cslib.Query.Certificate.certificate_root_accounting` applies.
* Both `Cslib.Query.Certificate.certificate_derandomized_accounting` and
  `Cslib.Query.Certificate.countQueries_certificate_derandomized_le` apply to
  `Cslib.Query.Certificate.Config.derandomized` with `γ = 1` and the same exact call.

Here `t = 1` and `pure (msf ends w S)` reads `w` at zero comparison cost, so these witness
satisfiability of the hypotheses rather than exercising non-trivial recursion (tracked in #8325).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MSFCertificateAccounting

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges: triangle `0, 1, 2` and self-loop `3` at `2`. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 2)

/-- Weights: the index of the edge. -/
def w : Fin 4 → ℕ := Fin.val

theorem levelT_pos (d : ℕ+) : 0 < levelT 1 d ^ 2 := by
  have := d.pos
  simp only [levelT, one_mul]
  positivity

/-- Trivial configuration: `γ = 1`, every edge in round `0`, every estimate *find*, and `msf` as
the exact call. -/
noncomputable def cfg : Config (Fin 3) (Fin 4) where
  γ := 1
  sched inst _ := ⟨0, levelT_pos inst.level⟩
  est _ _ _ := pure fun _ => .find
  msfSub ends S := pure (msf ends w S)

/-- Root instance on all three vertices and four edges. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem hw : Function.Injective w := Fin.val_injective

theorem hmsf : cfg.ExactMsf w := fun _ _ => rfl

theorem hS : ∀ e ∈ (univ : Finset (Fin 4)), ∀ v ∈ ends e, v ∈ (univ : Finset (Fin 3)) :=
  fun _ _ _ _ => mem_univ _

/-- The estimator answers *find* for every edge, so no child has an edge. -/
theorem child_edges_eq_empty (o : {ι : Type} → LEQuery (Fin 4) ι → ι)
    (inst : Instance (Fin 3) (Fin 4)) (i : ℕ) : (child cfg o inst i).edges = ∅ := by
  rw [edges_child]
  refine filter_false_of_mem fun e _ hproj => ?_
  have hp := projectable_of_maskAction_eq_project hproj
  rw [estimate, maskAction_of_projectable hp] at hproj
  simp [cfg] at hproj

/-- Every call is the root or has no edge. -/
theorem eq_root_or_edges_eq_empty (o : {ι : Type} → LEQuery (Fin 4) ι → ι) :
    ∀ c ∈ calls cfg o root, c = root ∨ c.edges = ∅ :=
  forall_mem_calls cfg o (fun c _ _ i => Or.inr (child_edges_eq_empty o c i)) (Or.inl rfl)

/-- **Hypothesis (i)** holds with `A = 0`. -/
theorem errorBound : ErrorBound cfg w root 0 := fun c hc => by
  have hle : (#(errors cfg w c) : ℝ) ≤ #c.edges := by
    exact_mod_cast card_le_card fun e he => (mem_errors.1 he).1
  rcases eq_root_or_edges_eq_empty _ c hc with rfl | h
  · have ht : levelT cfg.γ root.level = 1 := by simp [cfg, levelT]
    rw [ht]
    simp only [zero_mul, zero_add, Nat.cast_one, div_one]
    linarith [(Nat.cast_nonneg (#root.edges) : (0 : ℝ) ≤ _)]
  · rw [h] at hle ⊢
    simp only [card_empty, Nat.cast_zero] at hle ⊢
    simp [hle]

/-- **Hypothesis (ii)** holds with `B = 0`: the estimator makes no comparison. -/
theorem estCostBound : EstCostBound cfg w root 0 := fun c _ _ => by
  simp [estCost, cfg]

/-- **Lemma 3.1** applies to the trivial configuration: its hypotheses are satisfiable. -/
example : ∃ C : ℝ,
    (#((certificate cfg root).eval (LEQuery.keyOracle w)).forest +
        #(unsupported ends w ↑((certificate cfg root).eval (LEQuery.keyOracle w)).forest univ) +
        ((calls cfg (LEQuery.keyOracle w) root).map fun c =>
          ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S' => (#S' : ℝ)).sum).sum ≤
      8 * #(univ : Finset (Fin 4)) / (1 : ℕ) + C * √(#(univ : Finset (Fin 4)) *
        #(univ : Finset (Fin 3)))) := by
  obtain ⟨C, _, h⟩ := certificate_root_accounting 1 le_rfl le_rfl
  exact ⟨C, (h cfg w univ ends univ rfl hw hmsf hS (by simp) errorBound estCostBound).1⟩

/-- **Lemma 3.1** applies to the derandomized configuration (`γ = 1`) on the triangle, in both
the accounting form and the linear exact-subroutine cost form. -/
example : ∃ C C' : ℝ,
    let cfg' := Config.derandomized (V := Fin 3) 1 one_pos fun ends S => pure (msf ends w S)
    (#((certificate cfg' root).eval (LEQuery.keyOracle w)).forest +
        #(unsupported ends w ↑((certificate cfg' root).eval (LEQuery.keyOracle w)).forest univ) +
        ((calls cfg' (LEQuery.keyOracle w) root).map fun c =>
          ((msfInputs cfg' (LEQuery.keyOracle w) c).map fun S' => (#S' : ℝ)).sum).sum ≤
      8 * #(univ : Finset (Fin 4)) / (1 : ℕ) + C * √(#(univ : Finset (Fin 4)) *
        #(univ : Finset (Fin 3)))) ∧
    ((certificate cfg' root).countQueries (LEQuery.keyOracle w) : ℝ) ≤ C' * 4 := by
  obtain ⟨C, _, h1⟩ := certificate_derandomized_accounting 1 one_pos
  obtain ⟨_, C', h2⟩ := countQueries_certificate_derandomized_le 1 one_pos
  refine ⟨C, C', (h1 (fun ends S => pure (msf ends w S)) w univ ends univ hw (fun _ _ => rfl) hS
    (by simp)).1, ?_⟩
  have hcost := (h2 (fun ends S => pure (msf ends w S)) w univ ends univ hw (fun _ _ => rfl) hS
    (by simp)).2 0 le_rfl (fun _ _ _ _ => by simp)
  simpa using hcost

end CslibFrontierTests.MSFCertificateAccounting
