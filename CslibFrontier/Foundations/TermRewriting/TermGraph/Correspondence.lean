/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph.Matching
import CslibFrontier.Foundations.Data.Nat.Fields

/-!
# Paths of corresponding arguments

Number the ordered pairs of vertices of a graph with `n` rows from zero to
`n * n - 1`. Following a path in this graph advances both coordinates by the same
argument position, giving the correspondence test of [DworkKanellakisMitchell1984],
§5, Lemma 2. Ordered pairs retain the direction of matching.

The diagonal pairs let the same test detect cycles. The reduction for simple
graphs uses the unique predecessor of each nonleaf, even before acyclicity
has been established.

## Main results

* `TermGraph.WellFormed.aligned_iff` represents correspondence by bounded reachability.
* `TermGraph.acyclic_iff` detects a cycle using a diagonal query.
* `TermGraph.Simple.pairEdge_unique` gives unique predecessors at pairs with successors.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], pp. 47–48.
-/

public section

open Relation

namespace Cslib.TermRewriting.TermGraph

variable {S : Type*} [Inhabited S] {G : TermGraph S} {x y u v : ℕ}

/-- A cycle consists of one argument slot followed by a path back to its source.
Following the same slots in both coordinates lifts any such path to the diagonal. -/
theorem acyclic_iff :
    Acyclic G.Edge ↔ ∀ x < G.rows.length, ∀ i < G.arity x,
      ¬G.Aligned (G.child x i) (G.child x i) x x := by
  constructor
  · exact fun ac a ha i hi p => ac.irrefl a (.head' ⟨ha, i, hi, rfl⟩ p.paths.1)
  · intro h
    constructor
    intro a loop
    obtain ⟨b, ⟨ha, i, hi, rfl⟩, path⟩ := TransGen.head'_iff.mp loop
    exact h a ha i hi (ReflTransGen.lift (fun x => (x, x)) (p := G.Step) (fun x y e => by
      obtain ⟨hx, j, hj, rfl⟩ := e
      exact ⟨hx, hx, j, hj, hj, rfl⟩) _ _ path)

/-- A simple graph has at most one predecessor pair at each pair with an outgoing step. -/
private theorem Simple.unique_pred (h : G.Simple) {a b c d : ℕ × ℕ}
    (ha : G.Step a c) (hb : G.Step b c) (hd : G.Step c d) : a = b := by
  obtain ⟨ax, ay, i, ix, iy, rfl⟩ := ha
  obtain ⟨bx, by', j, jx, jy, e⟩ := hb
  obtain ⟨_, _, k, kx, ky, _⟩ := hd
  obtain ⟨ex, ey⟩ := Prod.mk.inj e
  exact Prod.ext (h _ ax i ix _ bx j jx ex (Nat.zero_lt_of_lt kx)).1
    (h _ ay i iy _ by' j jy ey (Nat.zero_lt_of_lt ky)).1

/-- Directed edge of the correspondence matrix indexed by ordered pairs in row-major order. -/
@[expose] def pairEdge (G : TermGraph S) (i j : ℕ) : Prop :=
  let n := G.rows.length
  G.Step (i / n, i % n) (j / n, j % n)

/-- For a simple graph the correspondence matrix inherits the unique predecessor property. -/
theorem Simple.pairEdge_unique (h : G.Simple) {a b c d : ℕ}
    (ha : G.pairEdge a c) (hb : G.pairEdge b c) (hd : G.pairEdge c d) : a = b := by
  let n := G.rows.length
  have e : (a / n, a % n) = (b / n, b % n) := h.unique_pred ha hb hd
  simpa only [Nat.div_add_mod] using congrArg (fun p => n * p.1 + p.2) e

private theorem split_pair {n : ℕ} (a : ℕ) {b : ℕ} (h : b < n) :
    ((n * a + b) / n, (n * a + b) % n) = (a, b) := by
  rw [Nat.add_comm, Nat.add_mul_div_left_of_lt a h, Nat.add_mul_mod_of_lt a h]

/-- The ordered-pair form of [DworkKanellakisMitchell1984], Lemma 2. The reflexive
closure supplies the diagonal entries of the correspondence matrix. -/
theorem WellFormed.aligned_iff (h : G.WellFormed) (hy : y < G.rows.length)
    (hv : v < G.rows.length) :
    G.Aligned x y u v ↔
      let n := G.rows.length
      ReflTransGen (fun a b => a < n * n ∧ b < n * n ∧ G.pairEdge a b)
        (n * x + y) (n * u + v) := by
  let n := G.rows.length
  constructor
  · apply ReflTransGen.lift (fun p : ℕ × ℕ => n * p.1 + p.2) (r := G.Step)
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb, i, ia, ib, e⟩
    have hc : c < n := (Prod.mk.inj e).1.symm ▸ h.closed a ha i ia
    have hd : d < n := (Prod.mk.inj e).2.symm ▸ h.closed b hb i ib
    refine ⟨Nat.mul_add_lt_mul_of_lt_of_lt ha hb, Nat.mul_add_lt_mul_of_lt_of_lt hc hd, ?_⟩
    change G.Step ((n * a + b) / n, (n * a + b) % n) ((n * c + d) / n, (n * c + d) % n)
    rw [split_pair a hb, split_pair c hd]
    exact ⟨ha, hb, i, ia, ib, e⟩
  · intro path
    have p := ReflTransGen.lift (fun i => (i / n, i % n)) (p := G.Step)
      (fun _ _ e => e.2.2) _ _ path
    change ReflTransGen G.Step ((n * x + y) / n, (n * x + y) % n)
      ((n * u + v) / n, (n * u + v) % n) at p
    rwa [split_pair x hy, split_pair u hv] at p

end Cslib.TermRewriting.TermGraph
