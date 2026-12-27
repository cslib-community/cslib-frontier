/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.ChongHanLam.Threads
import CslibFrontier.Foundations.Combinatorics.Multigraph.CircularLists

/-! Clients of the Chong–Han–Lam threads and of the merging of circular lists under module
encapsulation. -/

set_option linter.privateModule false

open Cslib.Algorithms.ChongHanLam Cslib.Multigraph Equiv

-- The schedule evaluates: thread 4 has received two reports after its first phase, and
-- the lists of thread 2 have at most one entry then.
example : reach 4 1 = 2 := by decide

example : cap 2 1 = 1 := by decide

-- A phase of a thread unfolds to one step on the lists before it.
example {V E W : Type*} [LinearOrder W] (ends : E → Sym2 V) (w : E → W) (S : Finset E)
    (bound : ℕ → ℕ) (B : ℕ → Set E) (i : ℕ) :
    lists ends w S bound B i 1 =
      step ends w (initial ends w S (cap i 0)) (between B (reach i 0) (reach i 1))
        (bound (cap i 0)) (cap i 1) := by
  rw [lists_succ, lists_zero]

-- The paper's length test, `c ^ 2`, is an instance of the forest theorem.
example {V E W : Type*} [LinearOrder W] [Finite V] (ends : E → Sym2 V) (w : E → W)
    (S : Finset E) (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) {n : ℕ} (hn : Nat.card V < 2 ^ (n + 1)) :
    upTo (report ends w S (· ^ 2)) n = msf ends w S :=
  upTo_report_eq_msf hw hloop hpar (fun _ => le_rfl) hn

/-- Two vertices with one edge between them. -/
private abbrev twoEnds : Unit → Sym2 Bool := fun _ => s(false, true)

-- One entry at each vertex: for no edges, each entry is a list of its own.
private theorem listing₀ : IsListing twoEnds ∅ (id : Bool → Bool) Set.univ 1 :=
  ⟨fun _ => Iff.rfl, fun _ _ => by rw [Perm.sameCycle_one, joins_empty_iff]; rfl⟩

-- Exchanging the successors of the two entries gives the single list for the edge.
example : IsListing twoEnds {()} (id : Bool → Bool) Set.univ (swap false true) := by
  simpa using listing₀.mul_swap (a := false) (b := true)
    ((1 : Perm Bool).injective.mem_periodicPts _) (Set.mem_univ _) (Set.mem_univ _)
    (e := ()) rfl (by simp)

-- The hypotheses of the forest theorem can be met: the same merge for the forest `{()}`.
example : IsListing twoEnds (∅ ∪ {()}) (id : Bool → Bool) Set.univ (1 * swap false true) :=
  listing₀.mul (θ := swap false true) (edge := fun _ => ()) (T := {()}) Set.finite_univ
    (fun d _ => ⟨Set.mem_univ d, rfl, by cases d <;> simp [twoEnds, Sym2.eq_swap]⟩)
    (fun d d' _ _ _ => by cases d <;> cases d' <;> simp)
    (fun _ _ => ⟨false, by simp, rfl⟩)
    (fun _ _ x y hxy => by
      have hne : x ≠ y := by rintro rfl; simp [twoEnds] at hxy
      simpa using hne)
