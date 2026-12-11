/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Black-box `TFNP` query separations via Nullstellensatz degree

This module formalizes the query-decision-tree to Nullstellensatz simulations of
Beame, Cook, Edmonds, Impagliazzo and Pitassi [BeameEtAl1998, §§2–4] and Göös, Kamath, Robere and
Sokolov [GoosKamathRobereSokolov2019, Theorem 4 & §5.2], yielding sharp linear black-box query
separations between the canonical `TFNP` subclasses:

- **`PPA^{dt} ⊄ PPAD^{dt}`**: the partner-oracle `Lonely_{2m+1}` problem admits a depth-`1`
  black-box `PPA` reduction (`exists_blackBoxPPAReduction_lonely`), while every black-box `PPAD`
  reduction solving `Lonely_{2m+1}` has query depth `d` satisfying `m ≤ 5 * d`
  (`lonely_ppad_depth_lower_bound`), proved by compiling `PPAD^{dt}` to `NS(ℚ)` refutations of
  `lonelyPolys m ℚ` of degree `≤ 5 * d + 1` (`ns_refutableInDegree_lonelyPolys_of_ppad`).
- **`PPP^{dt} ⊄ PPAD^{dt}`**: the function-oracle pigeonhole problem `Pigeon(n+1, n)` admits a
  depth-`1` black-box `PPP` reduction (`exists_blackBoxPPPReduction_pigeon`), while every black-box
  `PPAD` reduction solving `Pigeon(n+1, n)` (`n ≥ 2`) has query depth `d` satisfying
  `n + 1 ≤ 5 * d` (`pigeon_ppad_depth_lower_bound`), proved by compiling `PPAD^{dt}` to `NS(ℚ)`
  refutations of `algFPHP (n + 1) n ℚ` (`ns_refutableInDegree_algFPHP_of_ppad`) and applying the
  sharp `n + 1` Nullstellensatz degree lower bound for `algFPHP` over `ℚ` [BeameEtAl1996].
- **`PPA_3^{dt} ⊄ PPA^{dt}`**: any black-box `PPA` reduction of depth `d` solving a CNF search
  problem `φ` with duplicate-free clause variables compiles to an `NS(𝔽₂)` refutation of degree at
  most `7 * d` (`ns_refutableInDegree_cnf_of_ppa`). Applied to `CNF.mod3TseitinFormula` on
  `Multigraph.exists_expander` (`(3 : ZMod 2) ≠ 0`), `Mod3Tseitin` admits a constant-depth
  (`≤ 240`) canonical degree-`3` black-box `PPA_3` reduction
  (`exists_blackBoxPPA3Reduction_mod3Tseitin`), while every black-box `PPA` reduction requires
  depth `d` satisfying `n ≤ 126000 * d` (`exists_expander_mod3Tseitin_ppa_depth_lower_bound`).

## Main definitions

- `Cslib.Complexity.QueryDecisionTree`: adaptive query decision trees (`eval`, `depth`, `map`,
  `bind`).
- `Cslib.Complexity.BlackBoxPPADReduction`, `Cslib.Complexity.BlackBoxPPAReduction`,
  `Cslib.Complexity.BlackBoxPPPReduction`, `Cslib.Complexity.BlackBoxPPA3Reduction`: black-box
  query reductions to `EndOfLine`, `Leaf`, `Pigeon`, and canonical degree-`3` `Mod3Flow`.
- `Cslib.Complexity.lonelyQueryProblem`, `Cslib.Complexity.pigeonQueryProblem`,
  `Cslib.Complexity.cnfQueryProblem`: the three black-box total search problems.

## Main results

- `Cslib.Complexity.ns_refutableInDegree_lonelyPolys_of_ppad`,
  `Cslib.Complexity.lonely_ppad_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPAReduction_lonely`.
- `Cslib.Complexity.ns_refutableInDegree_algFPHP_of_ppad`,
  `Cslib.Complexity.pigeon_ppad_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPPReduction_pigeon`.
- `Cslib.Complexity.ns_refutableInDegree_cnf_of_ppa`,
  `Cslib.Complexity.mod3Tseitin_ppa_depth_lower_bound`,
  `Cslib.Complexity.exists_expander_mod3Tseitin_ppa_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPA3Reduction_mod3Tseitin`.

## References

* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*, Proc. London Math. Soc. s3-73(1), 1–26][BeameEtAl1996]
* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The relative complexity of NP
  search problems*, J. Comput. Syst. Sci. 57(1), 3–19, §§2–4][BeameEtAl1998]
* [M. Göös, P. Kamath, R. Robere, D. Sokolov, *Adventures in Monotone Complexity and TFNP*,
  ITCS 2019, LIPIcs 124, 38:1–38:19, Theorem 4 & §5.2][GoosKamathRobereSokolov2019]
-/

public section

namespace Cslib.Complexity

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-! ### General-alphabet adaptive query decision trees -/

/-- An adaptive query decision tree querying an oracle `Q → R` and outputting a value in `Ans`. -/
inductive QueryDecisionTree (Q R Ans : Type*) where
  /-- Output `out` without making any further oracle queries. -/
  | leaf (out : Ans) : QueryDecisionTree Q R Ans
  /-- Query `q : Q` and branch on the returned answer `r : R`. -/
  | branch (q : Q) (next : R → QueryDecisionTree Q R Ans) : QueryDecisionTree Q R Ans

namespace QueryDecisionTree

variable {Q R Ans Ans' : Type*}

/-- Evaluate a query decision tree on an oracle `f : Q → R`. -/
@[expose] def eval : QueryDecisionTree Q R Ans → (Q → R) → Ans
  | .leaf out, _ => out
  | .branch q next, f => (next (f q)).eval f

/-- Worst-case query depth of a decision tree over a finite answer alphabet `R`. -/
@[expose] def depth [Fintype R] : QueryDecisionTree Q R Ans → ℕ
  | .leaf _ => 0
  | .branch _ next => 1 + Finset.univ.sup fun r => (next r).depth

/-- Post-compose the output of a query decision tree with `g`. -/
@[expose] def map (g : Ans → Ans') : QueryDecisionTree Q R Ans → QueryDecisionTree Q R Ans'
  | .leaf out => .leaf (g out)
  | .branch q next => .branch q fun r => (next r).map g

/-- Sequentially compose two query decision trees. -/
@[expose] def bind :
    QueryDecisionTree Q R Ans → (Ans → QueryDecisionTree Q R Ans') → QueryDecisionTree Q R Ans'
  | .leaf out, k => k out
  | .branch q next, k => .branch q fun r => (next r).bind k

@[simp] theorem eval_leaf (out : Ans) (f : Q → R) :
    (leaf out : QueryDecisionTree Q R Ans).eval f = out := rfl

@[simp] theorem eval_branch (q : Q) (next : R → QueryDecisionTree Q R Ans) (f : Q → R) :
    (branch q next).eval f = (next (f q)).eval f := rfl

@[simp] theorem eval_map (g : Ans → Ans') (t : QueryDecisionTree Q R Ans) (f : Q → R) :
    (t.map g).eval f = g (t.eval f) := by
  induction t with
  | leaf out => rfl
  | branch q next ih => exact ih (f q)

@[simp] theorem eval_bind (t : QueryDecisionTree Q R Ans)
    (k : Ans → QueryDecisionTree Q R Ans') (f : Q → R) :
    (t.bind k).eval f = (k (t.eval f)).eval f := by
  induction t with
  | leaf out => rfl
  | branch q next ih => exact ih (f q)

@[simp] theorem depth_leaf [Fintype R] (out : Ans) :
    (leaf out : QueryDecisionTree Q R Ans).depth = 0 := rfl

theorem depth_branch_le [Fintype R] {q : Q} {next : R → QueryDecisionTree Q R Ans} {d : ℕ}
    (h : ∀ r, (next r).depth ≤ d) : (branch q next).depth ≤ d + 1 := by
  simp only [depth]
  have hsup : Finset.univ.sup (fun r => (next r).depth) ≤ d :=
    Finset.sup_le fun r _ => h r
  omega

theorem depth_next_lt [Fintype R] (q : Q) (next : R → QueryDecisionTree Q R Ans) (r : R) :
    (next r).depth + 1 ≤ (branch q next).depth := by
  have hle : (next r).depth ≤ Finset.univ.sup fun r' => (next r').depth :=
    Finset.le_sup (f := fun r' => (next r').depth) (Finset.mem_univ r)
  simp only [depth]
  omega

@[simp] theorem depth_map [Fintype R] (g : Ans → Ans') (t : QueryDecisionTree Q R Ans) :
    (t.map g).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ next ih =>
    simp only [map, depth]
    congr 1
    exact Finset.sup_congr rfl fun r _ => ih r

theorem depth_bind_le [Fintype R] (t : QueryDecisionTree Q R Ans)
    (k : Ans → QueryDecisionTree Q R Ans') {d₂ : ℕ} (hk : ∀ a, (k a).depth ≤ d₂) :
    (t.bind k).depth ≤ t.depth + d₂ := by
  induction t with
  | leaf out =>
    simp only [bind, depth_leaf, zero_add]
    exact hk out
  | branch q next ih =>
    simp only [bind, depth]
    have hsup : Finset.univ.sup (fun r => ((next r).bind k).depth) ≤
        Finset.univ.sup (fun r => (next r).depth) + d₂ :=
      Finset.sup_le fun r _ =>
        (ih r).trans (Nat.add_le_add_right
          (Finset.le_sup (f := fun r' => (next r').depth) (Finset.mem_univ r)) d₂)
    omega

end QueryDecisionTree

private theorem ns_exists_isProof_finset_sum {V R κ : Type*} [CommSemiring R]
    {F : List (MvPolynomial V R)} {s : Finset κ} {q : κ → MvPolynomial V R} {d : ℕ}
    (h : ∀ t ∈ s, ∃ P, NS.IsProof F P (q t) ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (∑ t ∈ s, q t) ∧ NS.degree F P ≤ d := by
  classical
  choose P hP hdeg using fun t : s => h t.val t.property
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum (F := F)
    (s.attach ×ˢ (Finset.univ : Finset (Fin F.length)))
    (fun p => F.get p.2) (fun p => P p.1 p.2)
    (fun p _ => List.get_mem F p.2)
    (fun p _ hne => (NS.degree_le_iff.mp (hdeg p.1)) p.2 hne)
  refine ⟨Q, ?_, hQd⟩
  rw [Finset.sum_product] at hQ
  exact hQ.trans <| (Finset.sum_congr rfl fun t _ => hP t).trans (Finset.sum_attach s q)

/-! ### Black-box `TFNP` reductions -/

/-- A **black-box `PPAD` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has predecessor, successor, and solution-decoding decision trees of depth `≤ d`,
and every `EndOfLine` solution relative to `0 : Fin numVerts` decodes to a valid solution. -/
structure BlackBoxPPADReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target directed `EndOfLine` graph (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the canonical source `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- Predecessor query decision tree for each vertex. -/
  pred : Fin numVerts → QueryDecisionTree Q R (Fin numVerts)
  /-- Successor query decision tree for each vertex. -/
  succ : Fin numVerts → QueryDecisionTree Q R (Fin numVerts)
  /-- Solution-decoding query decision tree for each vertex. -/
  decode : Fin numVerts → QueryDecisionTree Q R Sol
  /-- Depth bound on predecessor trees. -/
  pred_depth : ∀ v, (pred v).depth ≤ d
  /-- Depth bound on successor trees. -/
  succ_depth : ∀ v, (succ v).depth ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, (decode v).depth ≤ d
  /-- Soundness: every unbalanced vertex (or source with no active outgoing edge) decodes to a
  solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (let v₀ : Fin numVerts := ⟨0, numVerts_pos⟩
     let p (u : Fin numVerts) := (pred u).eval oracle
     let s (u : Fin numVerts) := (succ u).eval oracle
     let hasIn := v ≠ v₀ ∧ p v ≠ v ∧ s (p v) = v
     let hasOut := s v ≠ v ∧ s v ≠ v₀ ∧ p (s v) = v
     (v = v₀ ∧ ¬ hasOut) ∨ (v ≠ v₀ ∧ hasIn ≠ hasOut)) →
    Problem oracle ((decode v).eval oracle)

/-- A **black-box `PPA` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has two neighbor trees and a decoding tree of depth `≤ d`, and every `Leaf`
solution relative to `0 : Fin numVerts` decodes to a valid solution. -/
structure BlackBoxPPAReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target undirected degree-`≤ 2` graph (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the canonical vertex `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- First neighbor query decision tree for each vertex. -/
  nbr₁ : Fin numVerts → QueryDecisionTree Q R (Fin numVerts)
  /-- Second neighbor query decision tree for each vertex. -/
  nbr₂ : Fin numVerts → QueryDecisionTree Q R (Fin numVerts)
  /-- Solution-decoding query decision tree for each vertex. -/
  decode : Fin numVerts → QueryDecisionTree Q R Sol
  /-- Depth bound on first neighbor trees. -/
  nbr₁_depth : ∀ v, (nbr₁ v).depth ≤ d
  /-- Depth bound on second neighbor trees. -/
  nbr₂_depth : ∀ v, (nbr₂ v).depth ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, (decode v).depth ≤ d
  /-- Soundness: every `Leaf` solution (even-degree `0` or odd-degree `v ≠ 0`) decodes to a
  solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (let v₀ : Fin numVerts := ⟨0, numVerts_pos⟩
     let n₁ (u : Fin numVerts) := (nbr₁ u).eval oracle
     let n₂ (u : Fin numVerts) := (nbr₂ u).eval oracle
     let edge (u w : Fin numVerts) : Bool :=
       decide (u ≠ w ∧ (n₁ u = w ∨ n₂ u = w) ∧ (n₁ w = u ∨ n₂ w = u))
     let oddDeg : Bool :=
       edge v (n₁ v) != (edge v (n₂ v) && decide (n₂ v ≠ n₁ v))
     (oddDeg == decide (v ≠ v₀)) = true) →
    Problem oracle ((decode v).eval oracle)

/-- A **black-box `PPP` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has a pigeonhole map query tree of depth `≤ d`, and every preimage of `0` or
collision `(u, v)` decodes to a valid solution. -/
structure BlackBoxPPPReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target pigeonhole map (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the distinguished hole `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- Pigeonhole map query decision tree for each vertex. -/
  mapTree : Fin numVerts → QueryDecisionTree Q R (Fin numVerts)
  /-- Solution-decoding query decision tree for a pair of vertices. -/
  decode : Fin numVerts → Fin numVerts → QueryDecisionTree Q R Sol
  /-- Depth bound on pigeonhole map trees. -/
  mapTree_depth : ∀ v, (mapTree v).depth ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ u v, (decode u v).depth ≤ d
  /-- Soundness: every preimage of `0` or collision decodes to a solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (u v : Fin numVerts),
    ((mapTree u).eval oracle = ⟨0, numVerts_pos⟩ ∨
      (u ≠ v ∧ (mapTree u).eval oracle = (mapTree v).eval oracle)) →
    Problem oracle ((decode u v).eval oracle)

/-- A **black-box `PPA_3` reduction** of query depth at most `d` solving `Problem`: a canonical
degree-`3` (`Fin 3` ports per vertex) `ZMod 3`-weighted multigraph on `Fin numVerts` where every
vertex whose net active `ZMod 3` divergence differs from `if v = 0 then 1 else 0` decodes to a
valid solution. Because the port degree is fixed to `3`, verifying a vertex's divergence uses at
most `12 * d` oracle queries. -/
structure BlackBoxPPA3Reduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`. -/
  numVerts_pos : 0 < numVerts
  /-- Target port `(w, j')` referenced by port `(u, j)` (`j : Fin 3`). -/
  portTarget : Fin numVerts → Fin 3 → QueryDecisionTree Q R (Fin numVerts × Fin 3)
  /-- Oriented `ZMod 3` weight declared on port `(u, j)` (`j : Fin 3`). -/
  portWeight : Fin numVerts → Fin 3 → QueryDecisionTree Q R (ZMod 3)
  /-- Solution-decoding query decision tree for each vertex. -/
  decode : Fin numVerts → QueryDecisionTree Q R Sol
  /-- Depth bound on port-target trees. -/
  portTarget_depth : ∀ v j, (portTarget v j).depth ≤ d
  /-- Depth bound on port-weight trees. -/
  portWeight_depth : ∀ v j, (portWeight v j).depth ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, (decode v).depth ≤ d
  /-- Soundness: every vertex with unexpected `ZMod 3` divergence decodes to a solution. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (let v₀ : Fin numVerts := ⟨0, numVerts_pos⟩
     let activeWeight (u : Fin numVerts) (j : Fin 3) : ZMod 3 :=
       let tgt := (portTarget u j).eval oracle
       let c := (portWeight u j).eval oracle
       if tgt ≠ (u, j) ∧ (portTarget tgt.1 tgt.2).eval oracle = (u, j) ∧
           (portWeight tgt.1 tgt.2).eval oracle = -c then c else 0
     (∑ j : Fin 3, activeWeight v j) ≠ (if v = v₀ then 1 else 0)) →
    Problem oracle ((decode v).eval oracle)

/-! ### The three canonical black-box search problems -/

/-- **Partner-oracle `Lonely_{2m+1}`** [BeameEtAl1998, §2]: given a partner map
`f : Fin (2 * m + 1) → Fin (2 * m + 1)`, find a vertex `u` that is not properly paired in a
matching involution (`f u = u` or `f (f u) ≠ u`). -/
@[expose] def lonelyQueryProblem (m : ℕ) (f : Fin (2 * m + 1) → Fin (2 * m + 1))
    (u : Fin (2 * m + 1)) : Prop :=
  f u = u ∨ f (f u) ≠ u

/-- **Function-oracle `Pigeon(n + 1, n)`** [BeameEtAl1998, §2]: given `f : Fin (n + 1) → Fin n`,
find two distinct pigeons colliding in the same hole. -/
@[expose] def pigeonQueryProblem (n : ℕ) (f : Fin (n + 1) → Fin n)
    (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  p.1 ≠ p.2 ∧ f p.1 = f p.2

/-- **CNF search problem `SearchCNF φ`**: given a Boolean assignment `x : σ → Bool`, find a clause
of `φ` falsified by `x`. -/
@[expose] def cnfQueryProblem {σ : Type*} (φ : CNF σ) (x : σ → Bool) (c : Clause σ) : Prop :=
  c ∈ φ ∧ c.eval x = false

/-! ### Shared Nullstellensatz and list-factorization helpers -/

section Helpers

variable {V R : Type*} [CommRing R]

private theorem ns_isProof_zero (F : List (MvPolynomial V R)) (d : ℕ) :
    ∃ P, NS.IsProof F P 0 ∧ NS.degree F P ≤ d := by
  refine ⟨fun _ => 0, ?_, NS.degree_le_iff.mpr fun _ hi => absurd rfl hi⟩
  change ∑ i, F.get i * 0 = 0
  simp

private theorem ns_isProof_add {F : List (MvPolynomial V R)} {q₁ q₂ : MvPolynomial V R} {d : ℕ}
    (h₁ : ∃ P, NS.IsProof F P q₁ ∧ NS.degree F P ≤ d)
    (h₂ : ∃ P, NS.IsProof F P q₂ ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (q₁ + q₂) ∧ NS.degree F P ≤ d := by
  obtain ⟨P₁, hP₁, hd₁⟩ := h₁
  obtain ⟨P₂, hP₂, hd₂⟩ := h₂
  rw [NS.degree_le_iff] at hd₁ hd₂
  refine ⟨fun i => P₁ i + P₂ i, ?_, NS.degree_le_iff.mpr fun i hi => ?_⟩
  · change ∑ i, F.get i * (P₁ i + P₂ i) = q₁ + q₂
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hP₁ hP₂
  · by_cases h1 : P₁ i = 0
    · have h2 : P₂ i ≠ 0 := fun h2 => hi (by simp [h1, h2])
      simpa [h1] using hd₂ i h2
    · by_cases h2 : P₂ i = 0
      · simpa [h2] using hd₁ i h1
      · have hmax := MvPolynomial.totalDegree_add (P₁ i) (P₂ i)
        have hb1 := hd₁ i h1
        have hb2 := hd₂ i h2
        omega

private theorem ns_isProof_neg {F : List (MvPolynomial V R)} {q : MvPolynomial V R} {d : ℕ}
    (h : ∃ P, NS.IsProof F P q ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (-q) ∧ NS.degree F P ≤ d := by
  obtain ⟨P, hP, hd⟩ := h
  rw [NS.degree_le_iff] at hd
  refine ⟨fun i => -P i, ?_, NS.degree_le_iff.mpr fun i hi => ?_⟩
  · change ∑ i, F.get i * (-P i) = -q
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hP
  · have hne : P i ≠ 0 := fun h0 => hi (by simp [h0])
    simpa [MvPolynomial.totalDegree_neg] using hd i hne

private theorem ns_isProof_sub {F : List (MvPolynomial V R)} {q₁ q₂ : MvPolynomial V R} {d : ℕ}
    (h₁ : ∃ P, NS.IsProof F P q₁ ∧ NS.degree F P ≤ d)
    (h₂ : ∃ P, NS.IsProof F P q₂ ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (q₁ - q₂) ∧ NS.degree F P ≤ d := by
  rw [sub_eq_add_neg]
  exact ns_isProof_add h₁ (ns_isProof_neg h₂)

private theorem ns_isProof_mul_left {F : List (MvPolynomial V R)} {q : MvPolynomial V R}
    {d e : ℕ} (a : MvPolynomial V R) (ha : a.totalDegree ≤ e)
    (h : ∃ P, NS.IsProof F P q ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (a * q) ∧ NS.degree F P ≤ e + d := by
  obtain ⟨P, hP, hd⟩ := h
  rw [NS.degree_le_iff] at hd
  refine ⟨fun i => a * P i, ?_, NS.degree_le_iff.mpr fun i hi => ?_⟩
  · change ∑ i, F.get i * (a * P i) = a * q
    rw [← hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · have hne : P i ≠ 0 := fun h0 => hi (by simp [h0])
    have hm := MvPolynomial.totalDegree_mul a (P i)
    have hb := hd i hne
    omega

private theorem sym2_other_other {α : Type*} {e : Sym2 α} (hnd : ¬ e.IsDiag) {u : α}
    (hu : u ∈ e) (hoth : hu.other ∈ e) : hoth.other = u := by
  have hne : hu.other ≠ u := by
    intro h
    have hs := Sym2.other_spec hu
    rw [h] at hs
    exact hnd (hs ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hpair : s(hu.other, hoth.other) = s(hu.other, u) :=
    (Sym2.other_spec hoth).trans ((Sym2.other_spec hu).symm.trans Sym2.eq_swap)
  exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2) (fun h => absurd h.1 hne)

private theorem ns_isProof_single_mul {F : List (MvPolynomial V R)} {f g : MvPolynomial V R}
    {d : ℕ} (hf : f ∈ F) (hdeg : f.totalDegree + g.totalDegree ≤ d) :
    ∃ P, NS.IsProof F P (f * g) ∧ NS.degree F P ≤ d := by
  obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum (F := F) (s := ({()} : Finset Unit))
    (f := fun _ => f) (g := fun _ => g) (fun _ _ => hf) (d := d) fun _ _ _ => hdeg
  exact ⟨P, by simpa using hP, hPd⟩

private theorem totalDegree_list_prod_le {α : Type*} (f : α → MvPolynomial V R)
    (hf : ∀ a, (f a).totalDegree ≤ 1) (L : List α) :
    (L.map f).prod.totalDegree ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hm := MvPolynomial.totalDegree_mul (f a) (L.map f).prod
    have hfa := hf a
    omega

private theorem exists_mul_eq_prod_of_nodup_subset {α : Type*} (f : α → MvPolynomial V R)
    (hf : ∀ a, (f a).totalDegree ≤ 1) :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ a ∈ L₁, a ∈ L₂) →
      ∃ q : MvPolynomial V R, q.totalDegree + L₁.length ≤ L₂.length ∧
        (L₂.map f).prod = (L₁.map f).prod * q := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _
    exact ⟨(L₂.map f).prod, by simpa using totalDegree_list_prod_le f hf L₂, by simp⟩
  | cons a L₁ ih =>
    intro L₂ hnd hsub
    rw [List.nodup_cons] at hnd
    have ha₂ : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha₂
    have hsub' : ∀ b ∈ L₁, b ∈ pre ++ post := by
      intro b hb
      have hb₂ := hsub b (List.mem_cons_of_mem a hb)
      simp only [List.mem_append, List.mem_cons] at hb₂ ⊢
      rcases hb₂ with hpre | rfl | hpost
      · exact Or.inl hpre
      · exact absurd hb hnd.1
      · exact Or.inr hpost
    obtain ⟨q, hqdeg, hqeq⟩ := ih (pre ++ post) hnd.2 hsub'
    refine ⟨q, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hqdeg ⊢
      omega
    · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at hqeq ⊢
      rw [mul_left_comm (pre.map f).prod (f a), hqeq, ← mul_assoc]

end Helpers

/-! ### Generic `PPAD^{dt}` flow telescoping into Nullstellensatz -/

section PPADFlow

variable {Q R V K : Type*} [Fintype R] [CommRing K]

/-- Abstract algebraic indicator compilation for a query decision tree model over a polynomial
system `F`: exact `leaf`/`bind` laws, degree bounded by tree depth, and partition of unity modulo
`F`. -/
private structure TreeIndicatorSystem (Q R V K : Type*) [Fintype R] [CommRing K]
    (F : List (MvPolynomial V K)) where
  ind : ∀ {γ : Type} [DecidableEq γ], QueryDecisionTree Q R γ → γ → MvPolynomial V K
  ind_leaf : ∀ {γ : Type} [DecidableEq γ] (out y : γ),
    ind (.leaf out) y = if out = y then 1 else 0
  ind_bind : ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [DecidableEq γ₁] [DecidableEq γ₂]
    (t : QueryDecisionTree Q R γ₁) (k : γ₁ → QueryDecisionTree Q R γ₂) (c : γ₂),
    ind (t.bind k) c = ∑ a : γ₁, ind t a * ind (k a) c
  totalDegree_le : ∀ {γ : Type} [DecidableEq γ] (t : QueryDecisionTree Q R γ) (y : γ),
    (ind t y).totalDegree ≤ t.depth
  one_sub_sum_ns : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (t : QueryDecisionTree Q R γ),
    ∃ P, NS.IsProof F P (1 - ∑ y : γ, ind t y) ∧ NS.degree F P ≤ t.depth

private def ppadHasInTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    QueryDecisionTree Q R Bool :=
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  if v = v₀ then .leaf false
  else (red.pred v).bind fun u =>
    if u = v then .leaf false else (red.succ u).map fun w => decide (w = v)

private def ppadHasOutTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    QueryDecisionTree Q R Bool :=
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  (red.succ v).bind fun w =>
    if w = v ∨ w = v₀ then .leaf false else (red.pred w).map fun u => decide (u = v)

private def ppadJointTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    QueryDecisionTree Q R (Bool × Bool × Sol) :=
  (ppadHasInTree red v).bind fun bi =>
    (ppadHasOutTree red v).bind fun bo => (red.decode v).map fun s => (bi, bo, s)

private theorem depth_ppadHasInTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (ppadHasInTree red v).depth ≤ 2 * d := by
  dsimp only [ppadHasInTree]
  split_ifs
  · simp
  · have hp := red.pred_depth v
    have hb := QueryDecisionTree.depth_bind_le (red.pred v)
      (fun u => if u = v then .leaf false else (red.succ u).map fun w => decide (w = v))
      (d₂ := d) fun u => by split_ifs <;> simp [red.succ_depth]
    omega

private theorem depth_ppadHasOutTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (ppadHasOutTree red v).depth ≤ 2 * d := by
  dsimp only [ppadHasOutTree]
  have hs := red.succ_depth v
  have hb := QueryDecisionTree.depth_bind_le (red.succ v)
    (fun w => if w = v ∨ w = ⟨0, red.numVerts_pos⟩ then .leaf false
      else (red.pred w).map fun u => decide (u = v))
    (d₂ := d) fun w => by split_ifs <;> simp [red.pred_depth]
  omega

private theorem depth_ppadJointTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (ppadJointTree red v).depth ≤ 5 * d := by
  have h1 := depth_ppadHasInTree_le red v
  have h2 := depth_ppadHasOutTree_le red v
  have h3 : ∀ b₁ : Bool,
      ((ppadHasOutTree red v).bind fun b₂ => (red.decode v).map fun s => (b₁, b₂, s)).depth ≤
      3 * d := fun b₁ => by
    have hb := QueryDecisionTree.depth_bind_le (ppadHasOutTree red v)
      (fun b₂ => (red.decode v).map fun s => (b₁, b₂, s)) (d₂ := d)
      fun _ => by simp [red.decode_depth]
    omega
  have h4 := QueryDecisionTree.depth_bind_le (ppadHasInTree red v)
    (fun b₁ => (ppadHasOutTree red v).bind fun b₂ => (red.decode v).map fun s => (b₁, b₂, s))
    (d₂ := 3 * d) h3
  dsimp only [ppadJointTree]
  omega

private theorem ppadJointTree_sound {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) (bi bo : Bool)
    (a : Sol)
    (hcond : (v = ⟨0, red.numVerts_pos⟩ ∧ bi = false ∧ bo = false) ∨
      (v ≠ ⟨0, red.numVerts_pos⟩ ∧ bi ≠ bo))
    (f : Q → R) (hev : (ppadJointTree red v).eval f = (bi, bo, a)) : Problem f a := by
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  simp only [ppadJointTree, QueryDecisionTree.eval_bind, QueryDecisionTree.eval_map,
    Prod.mk.injEq] at hev
  obtain ⟨hbi, hbo, ha_eq⟩ := hev
  rw [← ha_eq]
  refine red.sound f v ?_
  have hin_iff : (ppadHasInTree red v).eval f = true ↔
      v ≠ v₀ ∧ (red.pred v).eval f ≠ v ∧ (red.succ ((red.pred v).eval f)).eval f = v := by
    dsimp only [ppadHasInTree]
    by_cases hv : v = v₀
    · simp [v₀, hv]
    · simp only [v₀, hv, ↓reduceIte, QueryDecisionTree.eval_bind, ne_eq, not_false_eq_true,
        true_and]
      by_cases hp : (red.pred v).eval f = v <;> simp [hp]
  have hout_iff : (ppadHasOutTree red v).eval f = true ↔
      (red.succ v).eval f ≠ v ∧ (red.succ v).eval f ≠ v₀ ∧
        (red.pred ((red.succ v).eval f)).eval f = v := by
    dsimp only [ppadHasOutTree]
    simp only [QueryDecisionTree.eval_bind]
    by_cases hs : (red.succ v).eval f = v ∨ (red.succ v).eval f = v₀
    · rcases hs with h | h <;> simp [v₀, h]
    · push Not at hs
      simp [v₀, hs.1, hs.2]
  rcases hcond with ⟨hv, rfl, rfl⟩ | ⟨hv, hne⟩
  · left
    refine ⟨hv, fun hout => ?_⟩
    have := hout_iff.mpr hout
    rw [hbo] at this
    exact Bool.false_ne_true this
  · right
    refine ⟨hv, fun heq => hne ?_⟩
    cases hbi_val : (ppadHasInTree red v).eval f <;> cases hbo_val : (ppadHasOutTree red v).eval f
    · rw [← hbi, ← hbo, hbi_val, hbo_val]
    · exfalso
      have := hin_iff.mpr (heq.mpr (hout_iff.mp hbo_val))
      rw [hbi_val] at this
      exact Bool.false_ne_true this
    · exfalso
      have := hout_iff.mpr (heq.mp (hin_iff.mp hbi_val))
      rw [hbo_val] at this
      exact Bool.false_ne_true this
    · rw [← hbi, ← hbo, hbi_val, hbo_val]

/-- Flow-telescoping reduction: if for every vertex `v` and every end-of-line solution leaf
`(b_in, b_out, a)` of the depth-`≤ 5d` joint tree `ppadJointTree red v`, its indicator polynomial
lies in the degree-`≤ 5d` Nullstellensatz ideal of `F`, then `F` has a degree-`≤ 5d`
Nullstellensatz refutation. -/
private theorem ppad_ns_refutation_of_joint_leaves {Sol : Type} [Finite Sol] [DecidableEq Sol]
    {Problem : (Q → R) → Sol → Prop} {d : ℕ} {F : List (MvPolynomial V K)}
    (sys : TreeIndicatorSystem Q R V K F) (red : BlackBoxPPADReduction Q R Sol Problem d)
    (hleaf : ∀ (v : Fin red.numVerts) (b_in b_out : Bool) (a : Sol),
      ((v = ⟨0, red.numVerts_pos⟩ ∧ b_in = false ∧ b_out = false) ∨
        (v ≠ ⟨0, red.numVerts_pos⟩ ∧ b_in ≠ b_out)) →
      ∃ P, NS.IsProof F P (sys.ind (ppadJointTree red v) (b_in, b_out, a)) ∧
        NS.degree F P ≤ 5 * d) :
    NS.RefutableInDegree F (5 * d) := by
  classical
  let _ := Fintype.ofFinite Sol
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  let E (a b : Fin red.numVerts) : MvPolynomial V K :=
    sys.ind (red.succ a) b * sys.ind (red.pred b) a
  let defect (v : Fin red.numVerts) : MvPolynomial V K :=
    if v = v₀ then
      1 - ∑ w ∈ Finset.univ.filter (fun w => w ≠ v₀), E v₀ w
    else
      (∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v) -
        (∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ v₀), E v w)
  -- Step 1: exact polynomial flow-telescoping identity `∑ v, defect v = 1`.
  have hsum_defect : ∑ v : Fin red.numVerts, defect v = 1 := by
    have hsplit : ∑ v : Fin red.numVerts, defect v =
        defect v₀ + ∑ v ∈ Finset.univ.erase v₀, defect v :=
      (Finset.add_sum_erase Finset.univ defect (Finset.mem_univ v₀)).symm
    rw [hsplit]
    have hdef0 : defect v₀ = 1 - ∑ w ∈ Finset.univ.filter (fun w => w ≠ v₀), E v₀ w := by
      dsimp only [defect]
      rw [ite_eq_left rfl]
    have hdef_ne : ∑ v ∈ Finset.univ.erase v₀, defect v =
        (∑ v ∈ Finset.univ.erase v₀, ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v) -
        (∑ v ∈ Finset.univ.erase v₀,
          ∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ v₀), E v w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      dsimp only [defect]
      rw [ite_eq_right hne]
    rw [hdef0, hdef_ne]
    -- Rewrite both double sums as indicator sums over `Fin red.numVerts × Fin red.numVerts`.
    have hin : ∑ v ∈ Finset.univ.erase v₀, ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v =
        ∑ u : Fin red.numVerts, ∑ v : Fin red.numVerts,
          if v ≠ v₀ ∧ u ≠ v then E u v else 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ v : Fin red.numVerts,
          (if v ≠ v₀ then ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v else 0) =
          ∑ u : Fin red.numVerts, if v ≠ v₀ ∧ u ≠ v then E u v else 0 := by
        intro v
        by_cases hv : v ≠ v₀
        · rw [ite_eq_left hv, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ≠ v <;> simp [hv, hu]
        · rw [ite_eq_right hv]
          symm
          exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hv h.1
      calc ∑ v ∈ Finset.univ.erase v₀, ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v
          = ∑ v : Fin red.numVerts,
              if v ≠ v₀ then ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v
            simp [Finset.mem_erase]
        _ = ∑ v : Fin red.numVerts, ∑ u : Fin red.numVerts,
              if v ≠ v₀ ∧ u ≠ v then E u v else 0 :=
            Finset.sum_congr rfl fun v _ => h1 v
    have hout : (∑ w ∈ Finset.univ.filter (fun w => w ≠ v₀), E v₀ w) +
        (∑ v ∈ Finset.univ.erase v₀,
          ∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ v₀), E v w) =
        ∑ u : Fin red.numVerts, ∑ v : Fin red.numVerts,
          if v ≠ v₀ ∧ u ≠ v then E u v else 0 := by
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => w ≠ v₀), E v₀ w =
          ∑ w : Fin red.numVerts, if w ≠ v₀ ∧ v₀ ≠ w then E v₀ w else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by
          by_cases hw : w ≠ v₀
          · simp [hw, hw.symm]
          · simp [hw]
      have hrest : ∑ u ∈ Finset.univ.erase v₀,
          ∑ w ∈ Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v₀), E u w =
          ∑ u ∈ Finset.univ.erase v₀, ∑ w : Fin red.numVerts,
            if w ≠ v₀ ∧ u ≠ w then E u w else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by
          by_cases h1 : w ≠ v₀ <;> by_cases h2 : u ≠ w <;> simp [h1, h2, ne_comm]
      rw [h0, hrest]
      exact Finset.add_sum_erase Finset.univ
        (fun u => ∑ v : Fin red.numVerts, if v ≠ v₀ ∧ u ≠ v then E u v else 0)
        (Finset.mem_univ v₀)
    rw [hin]
    linear_combination -hout
  -- Step 2: show each `defect v` has an NS proof of degree `≤ 5 * d`.
  have hdef_ns : ∀ v : Fin red.numVerts,
      ∃ P, NS.IsProof F P (defect v) ∧ NS.degree F P ≤ 5 * d := by
    intro v
    let hasInTree := ppadHasInTree red v
    let hasOutTree := ppadHasOutTree red v
    let jointTree := ppadJointTree red v
    have hdepth_in : hasInTree.depth ≤ 2 * d := depth_ppadHasInTree_le red v
    have hdepth_out : hasOutTree.depth ≤ 2 * d := depth_ppadHasOutTree_le red v
    have hind_map_decide : ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
        (t : QueryDecisionTree Q R γ) (x : γ),
        sys.ind (t.map fun y => decide (y = x)) true = sys.ind t x := by
      intro γ _ _ t x
      have hmap_eq : t.map (fun y => decide (y = x)) =
          t.bind fun y => .leaf (decide (y = x)) := by
        induction t with
        | leaf _ => rfl
        | branch q next ih => simp [QueryDecisionTree.map, QueryDecisionTree.bind, ih]
      rw [hmap_eq, sys.ind_bind]
      rw [Finset.sum_eq_single x]
      · simp [sys.ind_leaf]
      · intro y _ hne
        simp [sys.ind_leaf, hne]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    have hjoint_eq : ∀ bi bo a,
        sys.ind jointTree (bi, bo, a) =
          sys.ind hasInTree bi * sys.ind hasOutTree bo * sys.ind (red.decode v) a := by
      intro bi bo a
      have hmap_eq : ∀ (bi' bo' : Bool),
          (red.decode v).map (fun s => (bi', bo', s)) =
            (red.decode v).bind fun s => .leaf (bi', bo', s) := by
        intro bi' bo'
        generalize red.decode v = t
        induction t with
        | leaf _ => rfl
        | branch q next ih => simp [QueryDecisionTree.map, QueryDecisionTree.bind, ih]
      dsimp only [jointTree, ppadJointTree]
      rw [sys.ind_bind]
      rw [Finset.sum_eq_single bi]
      · rw [sys.ind_bind]
        rw [Finset.sum_eq_single bo]
        · rw [hmap_eq, sys.ind_bind (red.decode v), Finset.sum_eq_single a]
          · simp [sys.ind_leaf, mul_assoc, hasInTree, hasOutTree]
          · intro s _ hne
            have : (bi, bo, s) ≠ (bi, bo, a) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2
            simp [sys.ind_leaf, this]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        · intro bo' _ hne
          rw [hmap_eq, sys.ind_bind (red.decode v)]
          have hz : ∑ s : Sol, sys.ind (red.decode v) s *
              sys.ind (.leaf (bi, bo', s)) (bi, bo, a) = 0 :=
            Finset.sum_eq_zero fun s _ => by
              have : (bi, bo', s) ≠ (bi, bo, a) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1
              simp [sys.ind_leaf, this]
          rw [hz, mul_zero]
        · intro hbo
          exact absurd (Finset.mem_univ bo) hbo
      · intro bi' _ hne
        rw [sys.ind_bind]
        have hz : ∑ bo' : Bool, sys.ind hasOutTree bo' *
            sys.ind ((red.decode v).map fun s => (bi', bo', s)) (bi, bo, a) = 0 :=
          Finset.sum_eq_zero fun bo' _ => by
            rw [hmap_eq, sys.ind_bind (red.decode v)]
            have hz' : ∑ s : Sol, sys.ind (red.decode v) s *
                sys.ind (.leaf (bi', bo', s)) (bi, bo, a) = 0 :=
              Finset.sum_eq_zero fun s _ => by
                have : (bi', bo', s) ≠ (bi, bo, a) := fun h => hne (Prod.mk.inj h).1
                simp [sys.ind_leaf, this]
            rw [hz', mul_zero]
        rw [hz, mul_zero]
      · intro hbi
        exact absurd (Finset.mem_univ bi) hbi
    have hind_out : sys.ind hasOutTree true =
        ∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ v₀), E v w := by
      dsimp only [hasOutTree, ppadHasOutTree]
      rw [sys.ind_bind, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w = v ∨ w = v₀
      · have hnot : ¬(w ≠ v ∧ w ≠ v₀) := by tauto
        rw [ite_eq_left hw, ite_eq_right hnot, sys.ind_leaf]
        simp
      · have hcond : w ≠ v ∧ w ≠ v₀ := by tauto
        rw [ite_eq_right hw, ite_eq_left hcond, hind_map_decide]
    have hsol_pou := sys.one_sub_sum_ns (red.decode v)
    have hsol_deg : (red.decode v).depth ≤ d := red.decode_depth v
    by_cases hv : v = v₀
    · subst hv
      have hdef_eq : defect v₀ = 1 - sys.ind hasOutTree true := by
        simp only [defect, ↓reduceIte, hind_out]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w
        simp
      have hout_pou := sys.one_sub_sum_ns hasOutTree
      have hsum_bool_out : ∑ b : Bool, sys.ind hasOutTree b =
          sys.ind hasOutTree false + sys.ind hasOutTree true := by
        rw [Fintype.sum_bool, add_comm]
      have hdiff1 : defect v₀ - sys.ind hasOutTree false =
          1 - ∑ b : Bool, sys.ind hasOutTree b := by
        rw [hdef_eq, hsum_bool_out]
        ring
      have hdiff2 : sys.ind hasOutTree false -
          ∑ a : Sol, sys.ind jointTree (false, false, a) =
          sys.ind hasOutTree false * (1 - ∑ a : Sol, sys.ind (red.decode v₀) a) := by
        have hin0 : sys.ind hasInTree false = 1 := by
          simp [hasInTree, ppadHasInTree, v₀, sys.ind_leaf]
        simp_rw [hjoint_eq, hin0, one_mul, ← Finset.mul_sum]
        ring
      have hp1 : ∃ P, NS.IsProof F P (defect v₀ - sys.ind hasOutTree false) ∧
          NS.degree F P ≤ 5 * d := by
        rw [hdiff1]
        obtain ⟨P, hP, hPd⟩ := hout_pou
        exact ⟨P, hP, hPd.trans (by omega)⟩
      have hp2 : ∃ P, NS.IsProof F P
          (sys.ind hasOutTree false - ∑ a : Sol, sys.ind jointTree (false, false, a)) ∧
          NS.degree F P ≤ 5 * d := by
        rw [hdiff2]
        obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left (sys.ind hasOutTree false)
          ((sys.totalDegree_le hasOutTree false).trans hdepth_out) hsol_pou
        exact ⟨P, hP, hPd.trans (by omega)⟩
      have hp3 : ∃ P, NS.IsProof F P (∑ a : Sol, sys.ind jointTree (false, false, a)) ∧
          NS.degree F P ≤ 5 * d :=
        ns_exists_isProof_finset_sum fun a _ => hleaf v₀ false false a (Or.inl ⟨rfl, rfl, rfl⟩)
      have hid : defect v₀ = (defect v₀ - sys.ind hasOutTree false) +
          ((sys.ind hasOutTree false - ∑ a : Sol, sys.ind jointTree (false, false, a)) +
            ∑ a : Sol, sys.ind jointTree (false, false, a)) := by ring
      rw [hid]
      exact ns_isProof_add hp1 (ns_isProof_add hp2 hp3)
    · have hind_in : sys.ind hasInTree true =
          ∑ u ∈ Finset.univ.filter (fun u => u ≠ v), E u v := by
        dsimp only [hasInTree, ppadHasInTree]
        rw [ite_eq_right hv, sys.ind_bind, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u = v
        · rw [ite_eq_left hu, ite_eq_right (not_not.mpr hu), sys.ind_leaf]
          simp
        · rw [ite_eq_right hu, ite_eq_left hu, hind_map_decide]
          exact mul_comm _ _
      have hdef_eq : defect v = sys.ind hasInTree true - sys.ind hasOutTree true := by
        simp only [defect, hv, ↓reduceIte, hind_in, hind_out]
      have hin_pou := sys.one_sub_sum_ns hasInTree
      have hout_pou := sys.one_sub_sum_ns hasOutTree
      have hsum_in : ∑ b : Bool, sys.ind hasInTree b =
          sys.ind hasInTree false + sys.ind hasInTree true := by
        rw [Fintype.sum_bool, add_comm]
      have hsum_out : ∑ b : Bool, sys.ind hasOutTree b =
          sys.ind hasOutTree false + sys.ind hasOutTree true := by
        rw [Fintype.sum_bool, add_comm]
      -- Expand `I(in, true) - I(out, true)` into the two unbalanced pairs.
      have hstep1 : defect v -
          (sys.ind hasInTree true * sys.ind hasOutTree false -
            sys.ind hasInTree false * sys.ind hasOutTree true) =
          sys.ind hasInTree true * (1 - ∑ b : Bool, sys.ind hasOutTree b) -
          sys.ind hasOutTree true * (1 - ∑ b : Bool, sys.ind hasInTree b) := by
        rw [hdef_eq, hsum_in, hsum_out]
        ring
      have hp1 : ∃ P, NS.IsProof F P
          (defect v - (sys.ind hasInTree true * sys.ind hasOutTree false -
            sys.ind hasInTree false * sys.ind hasOutTree true)) ∧
          NS.degree F P ≤ 5 * d := by
        rw [hstep1]
        refine ns_isProof_sub ?_ ?_
        · obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left (sys.ind hasInTree true)
            ((sys.totalDegree_le hasInTree true).trans hdepth_in) hout_pou
          exact ⟨P, hP, hPd.trans (by omega)⟩
        · obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left (sys.ind hasOutTree true)
            ((sys.totalDegree_le hasOutTree true).trans hdepth_out) hin_pou
          exact ⟨P, hP, hPd.trans (by omega)⟩
      have hpair : ∀ (bi bo : Bool), bi ≠ bo →
          ∃ P, NS.IsProof F P (sys.ind hasInTree bi * sys.ind hasOutTree bo) ∧
            NS.degree F P ≤ 5 * d := by
        intro bi bo hne
        have hstep2 : sys.ind hasInTree bi * sys.ind hasOutTree bo -
            ∑ a : Sol, sys.ind jointTree (bi, bo, a) =
            (sys.ind hasInTree bi * sys.ind hasOutTree bo) *
              (1 - ∑ a : Sol, sys.ind (red.decode v) a) := by
          simp_rw [hjoint_eq, ← Finset.mul_sum]
          ring
        have hp2 : ∃ P, NS.IsProof F P
            (sys.ind hasInTree bi * sys.ind hasOutTree bo -
              ∑ a : Sol, sys.ind jointTree (bi, bo, a)) ∧ NS.degree F P ≤ 5 * d := by
          rw [hstep2]
          have hdeg : (sys.ind hasInTree bi * sys.ind hasOutTree bo).totalDegree ≤ 4 * d :=
            (MvPolynomial.totalDegree_mul _ _).trans <| by
              have := (sys.totalDegree_le hasInTree bi).trans hdepth_in
              have := (sys.totalDegree_le hasOutTree bo).trans hdepth_out
              omega
          obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left _ hdeg hsol_pou
          exact ⟨P, hP, hPd.trans (by omega)⟩
        have hp3 : ∃ P, NS.IsProof F P (∑ a : Sol, sys.ind jointTree (bi, bo, a)) ∧
            NS.degree F P ≤ 5 * d :=
          ns_exists_isProof_finset_sum fun a _ => hleaf v bi bo a (Or.inr ⟨hv, hne⟩)
        have hidp : sys.ind hasInTree bi * sys.ind hasOutTree bo =
            (sys.ind hasInTree bi * sys.ind hasOutTree bo -
              ∑ a : Sol, sys.ind jointTree (bi, bo, a)) +
            ∑ a : Sol, sys.ind jointTree (bi, bo, a) := by ring
        rw [hidp]
        exact ns_isProof_add hp2 hp3
      have hid : defect v =
          (defect v - (sys.ind hasInTree true * sys.ind hasOutTree false -
            sys.ind hasInTree false * sys.ind hasOutTree true)) +
          (sys.ind hasInTree true * sys.ind hasOutTree false -
            sys.ind hasInTree false * sys.ind hasOutTree true) := by ring
      rw [hid]
      exact ns_isProof_add hp1 (ns_isProof_sub (hpair true false (by decide))
        (hpair false true (by decide)))
  obtain ⟨P, hP, hPd⟩ := ns_exists_isProof_finset_sum (s := Finset.univ) (fun v _ => hdef_ns v)
  exact ⟨P, hsum_defect ▸ hP, hPd⟩

end PPADFlow

/-! ### 1. `PPA^{dt} ⊄ PPAD^{dt}` via `Lonely_{2m+1}` and `NS(ℚ)` -/

section LonelySeparation

variable {m : ℕ} {R : Type*} [CommRing R]

private noncomputable def partnerIndicatorPoly {γ : Type*} [DecidableEq γ] (R : Type*) [CommRing R]
    : QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ → γ →
      MvPolynomial (LonelyVar m) R
  | .leaf out, y => if out = y then 1 else 0
  | .branch u next, y =>
      ∑ e ∈ (incidentEdges m u).attach,
        X e.val * partnerIndicatorPoly R (next (mem_incidentEdges.mp e.property).other) y

private theorem partnerIndicatorPoly_bind {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁]
    [DecidableEq γ₂] (t : QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ₁)
    (k : γ₁ → QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ₂) (c : γ₂) :
    partnerIndicatorPoly (m := m) R (t.bind k) c =
      ∑ a : γ₁, partnerIndicatorPoly (m := m) R t a * partnerIndicatorPoly (m := m) R (k a) c := by
  induction t with
  | leaf out =>
    simp only [QueryDecisionTree.bind, partnerIndicatorPoly]
    rw [Finset.sum_eq_single out]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ out) h
  | branch u next ih =>
    simp only [QueryDecisionTree.bind, partnerIndicatorPoly, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring

private theorem totalDegree_partnerIndicatorPoly_le {γ : Type*} [DecidableEq γ]
    (t : QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ) (y : γ) :
    (partnerIndicatorPoly (m := m) R t y).totalDegree ≤ t.depth := by
  induction t with
  | leaf out =>
    simp only [partnerIndicatorPoly, QueryDecisionTree.depth_leaf]
    split_ifs <;> simp
  | branch u next ih =>
    simp only [partnerIndicatorPoly]
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    have hm := MvPolynomial.totalDegree_mul (X e.val : MvPolynomial (LonelyVar m) R)
      (partnerIndicatorPoly R (next (mem_incidentEdges.mp e.property).other) y)
    have hX := MvPolynomial.totalDegree_X_le (R := R) e.val
    have hih := ih (mem_incidentEdges.mp e.property).other
    have hlt := QueryDecisionTree.depth_next_lt u next (mem_incidentEdges.mp e.property).other
    omega

private theorem one_sub_sum_partnerIndicatorPoly_ns {γ : Type*} [Fintype γ] [DecidableEq γ]
    (t : QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ) :
    ∃ P, NS.IsProof (lonelyPolys m R) P (1 - ∑ y : γ, partnerIndicatorPoly (m := m) R t y) ∧
      NS.degree (lonelyPolys m R) P ≤ t.depth := by
  induction t with
  | leaf out =>
    have hsum : ∑ y : γ, partnerIndicatorPoly (m := m) R (.leaf out) y = 1 := by
      simp only [partnerIndicatorPoly]
      rw [Finset.sum_eq_single out]
      · simp
      · intro y _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ out) h
    rw [hsum, sub_self]
    exact ns_isProof_zero _ _
  | branch u next ih =>
    have hsum_eq : 1 - ∑ y : γ, partnerIndicatorPoly (m := m) R (.branch u next) y =
        lonelyVertexPoly u * 1 +
          ∑ e ∈ (incidentEdges m u).attach,
            X e.val * (1 - ∑ y : γ,
              partnerIndicatorPoly (m := m) R (next (mem_incidentEdges.mp e.property).other) y) :=
                  by
      simp only [partnerIndicatorPoly, lonelyVertexPoly, mul_one]
      rw [Finset.sum_comm]
      have hattach : ∑ e ∈ (incidentEdges m u).attach, (X e.val : MvPolynomial (LonelyVar m) R) =
          ∑ e ∈ incidentEdges m u, X e := Finset.sum_attach _ _
      simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib, hattach]
      ring
    rw [hsum_eq]
    have h1 : ∃ P, NS.IsProof (lonelyPolys m R) P (lonelyVertexPoly u * 1) ∧
        NS.degree (lonelyPolys m R) P ≤ (QueryDecisionTree.branch u next).depth := by
      refine ns_isProof_single_mul (lonelyVertexPoly_mem_lonelyPolys u) ?_
      have hd := totalDegree_lonelyVertexPoly_le (m := m) (R := R) u
      simp only [MvPolynomial.totalDegree_one, add_zero, QueryDecisionTree.depth]
      omega
    have h2 : ∃ P, NS.IsProof (lonelyPolys m R) P
        (∑ e ∈ (incidentEdges m u).attach,
          X e.val * (1 - ∑ y : γ,
            partnerIndicatorPoly (m := m) R (next (mem_incidentEdges.mp e.property).other) y)) ∧
        NS.degree (lonelyPolys m R) P ≤ (QueryDecisionTree.branch u next).depth := by
      refine ns_exists_isProof_finset_sum fun e _ => ?_
      obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left (X e.val : MvPolynomial (LonelyVar m) R)
        (MvPolynomial.totalDegree_X_le e.val) (ih (mem_incidentEdges.mp e.property).other)
      have hlt := QueryDecisionTree.depth_next_lt u next (mem_incidentEdges.mp e.property).other
      exact ⟨P, hP, hPd.trans (by omega)⟩
    exact ns_isProof_add h1 h2

/-- Convert a matching `M` on $K_{2m+1}$ into a total involution partner oracle. -/
private noncomputable def matchingInvolution (M : Finset (LonelyVar m)) :
    Fin (2 * m + 1) → Fin (2 * m + 1) :=
  open Classical in
  fun u =>
    if h : ∃ e ∈ M, u ∈ e.val then (h.choose_spec.2).other else u

private theorem matchingInvolution_edge {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {e : LonelyVar m} (he : e ∈ M) {u : Fin (2 * m + 1)} (hu : u ∈ e.val) :
    matchingInvolution M u = hu.other := by
  classical
  have hex : ∃ e' ∈ M, u ∈ e'.val := ⟨e, he, hu⟩
  simp only [matchingInvolution, hex, ↓reduceDIte]
  have heq : hex.choose = e := hM hex.choose hex.choose_spec.1 e he u hex.choose_spec.2 hu
  have hs1 : s(u, (hex.choose_spec.2).other) = e.val := heq ▸ Sym2.other_spec hex.choose_spec.2
  have hs2 : s(u, hu.other) = e.val := Sym2.other_spec hu
  have hpair : s(u, (hex.choose_spec.2).other) = s(u, hu.other) := hs1.trans hs2.symm
  have hne : hu.other ≠ u := by
    intro h
    rw [h] at hs2
    exact e.property (hs2 ▸ Sym2.mk_isDiag_iff.mpr rfl)
  exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2) (fun h => absurd h.1.symm hne)

private theorem matchingInvolution_not_lonely {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {a : Fin (2 * m + 1)} (ha : a ∈ coveredVerts M) :
    ¬ lonelyQueryProblem m (matchingInvolution M) a := by
  obtain ⟨e, he, hae⟩ := mem_coveredVerts.mp ha
  have hfa : matchingInvolution M a = hae.other := matchingInvolution_edge hM he hae
  have hoth_mem : hae.other ∈ e.val := by
    have h : hae.other ∈ s(a, hae.other) := Sym2.mem_mk_right _ _
    rwa [Sym2.other_spec hae] at h
  have hne : hae.other ≠ a := by
    intro h
    have hs := Sym2.other_spec hae
    rw [h] at hs
    exact e.property (hs ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hffa : matchingInvolution M hae.other = a := by
    rw [matchingInvolution_edge hM he hoth_mem]
    exact sym2_other_other e.property hae hoth_mem
  rintro (h1 | h2)
  · exact hne (hfa.symm.trans h1)
  · exact h2 (by rw [hfa, hffa])

private theorem exists_matching_extend_cover {M : Finset (LonelyVar m)} (hM : IsMatching M)
    (hcard : M.card < m) (a : Fin (2 * m + 1)) :
    ∃ M' : Finset (LonelyVar m), IsMatching M' ∧ M ⊆ M' ∧ a ∈ coveredVerts M' := by
  classical
  by_cases ha : a ∈ coveredVerts M
  · exact ⟨M, hM, Finset.Subset.refl M, ha⟩
  · have hfree_card : ((Finset.univ \ coveredVerts M).erase a).card = 2 * (m - M.card) := by
      finset_card [card_coveredVerts_of_isMatching hM]
    have hne : ((Finset.univ \ coveredVerts M).erase a).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_not : b ∉ coveredVerts M := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2
    let e : LonelyVar m := lonelyEdge a b hba.symm
    have he_match : IsMatching (insert e M) := by
      intro e₁ h₁ e₂ h₂ w hw₁ hw₂
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
        · exact absurd (mem_coveredVerts.mpr ⟨e₂, h₂', hw₂⟩) ha
        · exact absurd (mem_coveredVerts.mpr ⟨e₂, h₂', hw₂⟩) hb_not
      · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
        · exact absurd (mem_coveredVerts.mpr ⟨e₁, h₁', hw₁⟩) ha
        · exact absurd (mem_coveredVerts.mpr ⟨e₁, h₁', hw₁⟩) hb_not
      · exact hM e₁ h₁' e₂ h₂' w hw₁ hw₂
    refine ⟨insert e M, he_match, Finset.subset_insert _ _,
      mem_coveredVerts.mpr ⟨e, Finset.mem_insert_self _ _, Sym2.mem_mk_left a b⟩⟩

private theorem exists_ns_prod_mul_partnerIndicatorPoly {γ : Type*} [DecidableEq γ]
    (a : Fin (2 * m + 1)) (y : γ) :
    ∀ (t : QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) γ) (S : List (LonelyVar m)),
      S.length + t.depth < m →
      (∀ f : Fin (2 * m + 1) → Fin (2 * m + 1),
        (∀ e ∈ S, ∀ u, (hu : u ∈ e.val) → f u = hu.other) →
        t.eval f = y → lonelyQueryProblem m f a) →
      ∃ P, NS.IsProof (lonelyPolys m R) P
          ((S.map X).prod * partnerIndicatorPoly (m := m) R t y) ∧
        NS.degree (lonelyPolys m R) P ≤ S.length + t.depth := by
  classical
  intro t
  induction t with
  | leaf out =>
    intro S hlen hsound
    by_cases hout : out = y
    · subst hout
      simp only [partnerIndicatorPoly, ↓reduceIte, mul_one, QueryDecisionTree.depth_leaf,
        add_zero] at hlen ⊢
      by_cases hM : IsMatching S.toFinset
      · exfalso
        have hcard : S.toFinset.card < m := (List.toFinset_card_le S).trans_lt hlen
        obtain ⟨M', hM', hsub, ha'⟩ := exists_matching_extend_cover hM hcard a
        have hagrees : ∀ e ∈ S, ∀ u, (hu : u ∈ e.val) → matchingInvolution M' u = hu.other :=
          fun e he u hu => matchingInvolution_edge hM' (hsub (List.mem_toFinset.mpr he)) hu
        exact matchingInvolution_not_lonely hM' ha' (hsound (matchingInvolution M') hagrees rfl)
      · unfold IsMatching at hM
        push Not at hM
        obtain ⟨e₁, he₁, e₂, he₂, u, hu₁, hu₂, hne⟩ := hM
        have hsub : ∀ e ∈ [e₁, e₂], e ∈ S := fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact List.mem_toFinset.mp he₁
          · exact List.mem_toFinset.mp he₂
        have hnd : ([e₁, e₂] : List (LonelyVar m)).Nodup := by simp [hne]
        obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
          (fun e : LonelyVar m => (X e : MvPolynomial (LonelyVar m) R))
          (fun e => MvPolynomial.totalDegree_X_le e) [e₁, e₂] S hnd hsub
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.length_cons, List.length_nil] at hqdeg hqeq
        rw [hqeq]
        refine ns_isProof_single_mul (lonelyConflict_mem_lonelyPolys hne hu₁ hu₂) ?_
        have hd1 : (X e₁ * X e₂ : MvPolynomial (LonelyVar m) R).totalDegree ≤ 2 := by
          total_degree
        omega
    · simp only [partnerIndicatorPoly, hout, ↓reduceIte, mul_zero]
      exact ns_isProof_zero _ _
  | branch u next ih =>
    intro S hlen hsound
    simp only [partnerIndicatorPoly, Finset.mul_sum]
    refine ns_exists_isProof_finset_sum fun e _ => ?_
    have hlt := QueryDecisionTree.depth_next_lt u next (mem_incidentEdges.mp e.property).other
    have heq : (S.map X).prod * (X e.val *
        partnerIndicatorPoly (m := m) R (next (mem_incidentEdges.mp e.property).other) y) =
        ((e.val :: S).map X).prod *
          partnerIndicatorPoly (m := m) R (next (mem_incidentEdges.mp e.property).other) y := by
      simp only [List.map_cons, List.prod_cons]
      ring
    rw [heq]
    have hsound' : ∀ f : Fin (2 * m + 1) → Fin (2 * m + 1),
        (∀ e' ∈ e.val :: S, ∀ w, (hw : w ∈ e'.val) → f w = hw.other) →
        (next (mem_incidentEdges.mp e.property).other).eval f = y → lonelyQueryProblem m f a := by
      intro f hf heval
      have hfu : f u = (mem_incidentEdges.mp e.property).other :=
        hf e.val (List.mem_cons_self ..) u (mem_incidentEdges.mp e.property)
      refine hsound f (fun e' he' => hf e' (List.mem_cons_of_mem _ he')) ?_
      simpa [QueryDecisionTree.eval_branch, hfu] using heval
    obtain ⟨P, hP, hPd⟩ := ih (mem_incidentEdges.mp e.property).other (e.val :: S)
      (by simp only [List.length_cons]; omega) hsound'
    exact ⟨P, hP, hPd.trans (by simp only [List.length_cons]; omega)⟩

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Lonely_{2m+1}`** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, §5]: over every commutative ring `R`, any black-box `PPAD` reduction
of depth `d` solving `lonelyQueryProblem m` induces a Nullstellensatz refutation of
`lonelyPolys m R` of degree at most `5 * d + 1`. -/
theorem ns_refutableInDegree_lonelyPolys_of_ppad {m d : ℕ} (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) d) :
    NS.RefutableInDegree (lonelyPolys m R) (5 * d + 1) := by
  by_cases hsmall : 5 * d < m
  · let sys : TreeIndicatorSystem (Fin (2 * m + 1)) (Fin (2 * m + 1)) (LonelyVar m) R
        (lonelyPolys m R) :=
      { ind := fun t y => partnerIndicatorPoly (m := m) R t y
        ind_leaf := fun _ _ => rfl
        ind_bind := fun t k c => partnerIndicatorPoly_bind (m := m) (R := R) t k c
        totalDegree_le := fun t y => totalDegree_partnerIndicatorPoly_le (m := m) (R := R) t y
        one_sub_sum_ns := fun t => one_sub_sum_partnerIndicatorPoly_ns (m := m) (R := R) t }
    have h5d : NS.RefutableInDegree (lonelyPolys m R) (5 * d) := by
      refine ppad_ns_refutation_of_joint_leaves sys red fun v bi bo a hcond => ?_
      have hdepth := depth_ppadJointTree_le red v
      obtain ⟨P, hP, hPd⟩ := exists_ns_prod_mul_partnerIndicatorPoly (m := m) (R := R) a (bi, bo, a)
        (ppadJointTree red v) [] (by simpa using lt_of_le_of_lt hdepth hsmall)
        (fun f _ hev => ppadJointTree_sound red v bi bo a hcond f hev)
      exact ⟨P, by simpa using hP, hPd.trans (by simpa using hdepth)⟩
    exact h5d.mono (List.Subset.refl _) (by omega)
  · exact (NS.refutableInDegree_lonelyPolys m R).mono (List.Subset.refl _) (by omega)

/-- **Linear `PPAD^{dt}` lower bound for `Lonely_{2m+1}`** [BeameEtAl1998, §3, Theorem 3; §4]:
every black-box `PPAD` reduction of depth `d` solving `lonelyQueryProblem m` satisfies
`m ≤ 5 * d`. -/
theorem lonely_ppad_depth_lower_bound {m d : ℕ}
    (red : BlackBoxPPADReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) d) : m ≤ 5 * d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · have href := ns_refutableInDegree_lonelyPolys_of_ppad ℚ red
    have hfac : ((2 ^ m * m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have hge := (NS.refutableInDegree_lonelyPolys_iff hm hfac).mp href
    omega

/-- **Depth-`1` black-box `PPA` upper bound for `Lonely_{2m+1}`**: `lonelyQueryProblem m` lies in
`PPA^{dt}` with query depth `1`, witnessing `PPA^{dt} ⊄ PPAD^{dt}` together with
`lonely_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPAReduction_lonely (m : ℕ) :
    Nonempty (BlackBoxPPAReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) 1) := by
  -- 2-port undirected degree-≤ 2 graph on `2 * (2 * m + 1)` vertices:
  -- index `2 * u` is the "fixed-pair" port of `u`, index `2 * u + 1` is the "matching" port of `u`.
  -- Fixed-pair port `0 = 2 * 0` has no fixed pair (only internal edge to `1`), so `0` has degree 1.
  -- Fixed-pair ports `2 * (2k+1)` and `2 * (2k+2)` are paired with each other (degree 2).
  -- Matching port `2 * u + 1` has internal edge to `2 * u` plus oracle edge to `2 * f(u) + 1`.
  let flipPair (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
    if hu0 : u.val = 0 then u
    else if hodd : u.val % 2 = 1 then ⟨u.val + 1, by omega⟩
    else ⟨u.val - 1, by omega⟩
  have hflip_invol : ∀ u : Fin (2 * m + 1), flipPair (flipPair u) = u := by
    intro u
    by_cases h0 : u.val = 0
    · simp only [flipPair, h0, ↓reduceDIte]
    · by_cases h1 : u.val % 2 = 1
      · have ha : flipPair u = ⟨u.val + 1, by omega⟩ := by
          simp only [flipPair, h0, h1, ↓reduceDIte]
        rw [ha]
        have h0' : ¬ u.val + 1 = 0 := by omega
        have h1' : ¬ (u.val + 1) % 2 = 1 := by omega
        ext
        simp only [flipPair, h0', h1', ↓reduceDIte]
        omega
      · have ha : flipPair u = ⟨u.val - 1, by omega⟩ := by
          simp only [flipPair, h0, h1, ↓reduceDIte]
        rw [ha]
        have h0' : ¬ u.val - 1 = 0 := by omega
        have h1' : (u.val - 1) % 2 = 1 := by omega
        ext
        simp only [flipPair, h0', h1', ↓reduceDIte]
        omega
  have hflip_eq_iff : ∀ u : Fin (2 * m + 1), flipPair u = u ↔ u.val = 0 := by
    intro u
    constructor
    · intro h
      have hv := congrArg Fin.val h
      by_cases h0 : u.val = 0
      · exact h0
      · by_cases h1 : u.val % 2 = 1
        · simp only [flipPair, h0, h1, ↓reduceDIte] at hv
          omega
        · simp only [flipPair, h0, h1, ↓reduceDIte] at hv
          omega
    · intro h
      ext
      simp only [flipPair, h, ↓reduceDIte]
  let nbr₁ (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * (2 * m + 1))) :=
    if hv : v.val % 2 = 0 then
      .leaf ⟨2 * (flipPair ⟨v.val / 2, by omega⟩).val, by omega⟩
    else
      .branch ⟨v.val / 2, by omega⟩ fun w => .leaf ⟨2 * w.val + 1, by omega⟩
  let nbr₂ (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * (2 * m + 1))) :=
    if hv : v.val % 2 = 0 then
      .leaf ⟨v.val + 1, by omega⟩
    else
      .leaf ⟨v.val - 1, by omega⟩
  let decode (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1)) :=
    .leaf ⟨v.val / 2, by omega⟩
  refine ⟨⟨2 * (2 * m + 1), by omega, nbr₁, nbr₂, decode, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    dsimp only [nbr₁]
    split_ifs
    · simp
    · exact QueryDecisionTree.depth_branch_le (d := 0) fun _ => le_rfl
  · intro v
    dsimp only [nbr₂]
    split_ifs <;> simp
  · intro v
    simp [decode]
  · intro f v hleaf
    set v₀ : Fin (2 * (2 * m + 1)) := ⟨0, by omega⟩
    let n₁ (u : Fin (2 * (2 * m + 1))) := (nbr₁ u).eval f
    let n₂ (u : Fin (2 * (2 * m + 1))) := (nbr₂ u).eval f
    let edge (u w : Fin (2 * (2 * m + 1))) : Bool :=
      decide (u ≠ w ∧ (n₁ u = w ∨ n₂ u = w) ∧ (n₁ w = u ∨ n₂ w = u))
    have hn2_invol : ∀ w : Fin (2 * (2 * m + 1)), n₂ (n₂ w) = w := by
      intro w
      by_cases hw : w.val % 2 = 0
      · have h1 : n₂ w = ⟨w.val + 1, by omega⟩ := by simp [n₂, nbr₂, hw]
        have h2 : ¬ (w.val + 1) % 2 = 0 := by omega
        ext
        simp only [h1, n₂, nbr₂, h2, ↓reduceDIte, QueryDecisionTree.eval_leaf]
        omega
      · have h1 : n₂ w = ⟨w.val - 1, by omega⟩ := by simp [n₂, nbr₂, hw]
        have h2 : (w.val - 1) % 2 = 0 := by omega
        ext
        simp only [h1, n₂, nbr₂, h2, ↓reduceDIte, QueryDecisionTree.eval_leaf]
        omega
    have hn2_ne : ∀ w : Fin (2 * (2 * m + 1)), w ≠ n₂ w := by
      intro w h
      have hv := congrArg Fin.val h
      by_cases hw : w.val % 2 = 0
      · simp only [n₂, nbr₂, hw, ↓reduceDIte, QueryDecisionTree.eval_leaf] at hv
        omega
      · simp only [n₂, nbr₂, hw, ↓reduceDIte, QueryDecisionTree.eval_leaf] at hv
        omega
    have hedge2 : ∀ w : Fin (2 * (2 * m + 1)), edge w (n₂ w) = true := fun w => by
      simp [edge, hn2_ne w, hn2_invol w]
    have hn1_ne_n2 : ∀ w : Fin (2 * (2 * m + 1)), n₂ w ≠ n₁ w := by
      intro w h
      have hv := congrArg Fin.val h
      by_cases hw : w.val % 2 = 0
      · simp only [n₁, n₂, nbr₁, nbr₂, hw, ↓reduceDIte, QueryDecisionTree.eval_leaf] at hv
        omega
      · simp only [n₁, n₂, nbr₁, nbr₂, hw, ↓reduceDIte, QueryDecisionTree.eval_branch,
          QueryDecisionTree.eval_leaf] at hv
        omega
    have hodd_eq : (edge v (n₁ v) != (edge v (n₂ v) && decide (n₂ v ≠ n₁ v))) =
        !(edge v (n₁ v)) := by
      rw [hedge2 v, decide_eq_true (hn1_ne_n2 v)]
      cases edge v (n₁ v) <;> rfl
    change ((edge v (n₁ v) != (edge v (n₂ v) && decide (n₂ v ≠ n₁ v))) ==
      decide (v ≠ v₀)) = true at hleaf
    rw [hodd_eq] at hleaf
    by_cases hv_even : v.val % 2 = 0
    · let u : Fin (2 * m + 1) := ⟨v.val / 2, by omega⟩
      have hn1_v : n₁ v = ⟨2 * (flipPair u).val, by omega⟩ := by
        simp [n₁, nbr₁, hv_even, u]
      have hn1_val : (n₁ v).val = 2 * (flipPair u).val := by rw [hn1_v]
      have hn1_n1 : n₁ (n₁ v) = v := by
        have hev : (n₁ v).val % 2 = 0 := by
          rw [hn1_val]
          omega
        have hdiv : (⟨(n₁ v).val / 2, by omega⟩ : Fin (2 * m + 1)) = flipPair u := by
          ext
          dsimp only
          rw [hn1_val]
          omega
        ext
        simp only [n₁, nbr₁, hev, ↓reduceDIte, QueryDecisionTree.eval_leaf, hdiv, hflip_invol]
        dsimp only [u]
        omega
      have hedge1 : edge v (n₁ v) = decide (v ≠ v₀) := by
        have hne_iff : v ≠ n₁ v ↔ v ≠ v₀ := by
          rw [ne_eq, ne_eq, not_iff_not]
          constructor
          · intro h
            have hval : v.val = 2 * (flipPair u).val := by rw [← hn1_val, ← h]
            have hfu : flipPair u = u := by
              ext
              change (flipPair u).val = v.val / 2
              omega
            have hu0 : u.val = 0 := (hflip_eq_iff u).mp hfu
            ext
            change v.val = 0
            change v.val / 2 = 0 at hu0
            omega
          · intro h
            have hv0 : v.val = 0 := congrArg Fin.val h
            have hu0 : u.val = 0 := by
              change v.val / 2 = 0
              omega
            have hfu : flipPair u = u := (hflip_eq_iff u).mpr hu0
            ext
            rw [hn1_val, hfu]
            change v.val = 2 * (v.val / 2)
            omega
        simp only [edge, hn1_n1, true_or, and_true, hne_iff]
      rw [hedge1] at hleaf
      cases decide (v ≠ v₀) <;> simp at hleaf
    · have hv_ne0 : v ≠ v₀ := fun h => hv_even (by
        rw [h]
        rfl)
      simp only [hv_ne0, ne_eq, not_false_eq_true, decide_true, beq_true,
        Bool.not_eq_true'] at hleaf
      let u : Fin (2 * m + 1) := ⟨v.val / 2, by omega⟩
      change lonelyQueryProblem m f u
      by_contra hnot
      unfold lonelyQueryProblem at hnot
      push Not at hnot
      obtain ⟨hfu_ne, hffu⟩ := hnot
      have hn1_v : n₁ v = ⟨2 * (f u).val + 1, by omega⟩ := by
        simp [n₁, nbr₁, hv_even, u]
      have hn1_val : (n₁ v).val = 2 * (f u).val + 1 := by rw [hn1_v]
      have hne_vn1 : v ≠ n₁ v := by
        intro h
        have hv' : v.val = 2 * (f u).val + 1 := by rw [← hn1_val, ← h]
        exact hfu_ne (by
          ext
          change (f u).val = v.val / 2
          omega)
      have hn1_n1 : n₁ (n₁ v) = v := by
        have hnot_even : ¬ (n₁ v).val % 2 = 0 := by
          rw [hn1_val]
          omega
        have hdiv : (⟨(n₁ v).val / 2, by omega⟩ : Fin (2 * m + 1)) = f u := by
          ext
          dsimp only
          rw [hn1_val]
          omega
        ext
        simp only [n₁, nbr₁, hnot_even, ↓reduceDIte, QueryDecisionTree.eval_branch,
          QueryDecisionTree.eval_leaf, hdiv, hffu]
        dsimp only [u]
        omega
      have ht : edge v (n₁ v) = true := by
        simp [edge, hne_vn1, hn1_n1]
      rw [ht] at hleaf
      exact Bool.noConfusion hleaf

end LonelySeparation

/-! ### 2. `PPP^{dt} ⊄ PPAD^{dt}` via `algFPHP (n + 1) n ℚ` -/

section PigeonSeparation

variable {m n : ℕ} {R : Type*} [CommRing R]

private noncomputable def funcIndicatorPoly {γ : Type*} [DecidableEq γ] (R : Type*) [CommRing R] :
    QueryDecisionTree (Fin m) (Fin n) γ → γ → MvPolynomial (Fin m × Fin n) R
  | .leaf out, y => if out = y then 1 else 0
  | .branch i next, y => ∑ j : Fin n, X (i, j) * funcIndicatorPoly R (next j) y

private theorem funcIndicatorPoly_bind {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁]
    [DecidableEq γ₂] (t : QueryDecisionTree (Fin m) (Fin n) γ₁)
    (k : γ₁ → QueryDecisionTree (Fin m) (Fin n) γ₂) (c : γ₂) :
    funcIndicatorPoly (m := m) (n := n) R (t.bind k) c =
      ∑ a : γ₁, funcIndicatorPoly (m := m) (n := n) R t a *
        funcIndicatorPoly (m := m) (n := n) R (k a) c := by
  induction t with
  | leaf out =>
    simp only [QueryDecisionTree.bind, funcIndicatorPoly]
    rw [Finset.sum_eq_single out]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ out) h
  | branch i next ih =>
    simp only [QueryDecisionTree.bind, funcIndicatorPoly, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

private theorem totalDegree_funcIndicatorPoly_le {γ : Type*} [DecidableEq γ]
    (t : QueryDecisionTree (Fin m) (Fin n) γ) (y : γ) :
    (funcIndicatorPoly (m := m) (n := n) R t y).totalDegree ≤ t.depth := by
  induction t with
  | leaf out =>
    simp only [funcIndicatorPoly, QueryDecisionTree.depth_leaf]
    split_ifs <;> simp
  | branch i next ih =>
    simp only [funcIndicatorPoly]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    have hm := MvPolynomial.totalDegree_mul (X (i, j) : MvPolynomial (Fin m × Fin n) R)
      (funcIndicatorPoly R (next j) y)
    have hX := MvPolynomial.totalDegree_X_le (R := R) (i, j)
    have hih := ih j
    have hlt := QueryDecisionTree.depth_next_lt i next j
    omega

private theorem one_sub_sum_funcIndicatorPoly_ns {γ : Type*} [Fintype γ] [DecidableEq γ]
    (t : QueryDecisionTree (Fin m) (Fin n) γ) :
    ∃ P, NS.IsProof (algFPHP m n R) P
        (1 - ∑ y : γ, funcIndicatorPoly (m := m) (n := n) R t y) ∧
      NS.degree (algFPHP m n R) P ≤ t.depth := by
  induction t with
  | leaf out =>
    have hsum : ∑ y : γ, funcIndicatorPoly (m := m) (n := n) R (.leaf out) y = 1 := by
      simp only [funcIndicatorPoly]
      rw [Finset.sum_eq_single out]
      · simp
      · intro y _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ out) h
    rw [hsum, sub_self]
    exact ns_isProof_zero _ _
  | branch i next ih =>
    have hsum_eq : 1 - ∑ y : γ, funcIndicatorPoly (m := m) (n := n) R (.branch i next) y =
        algPHPPigeonPoly i * 1 +
          ∑ j : Fin n, X (i, j) *
            (1 - ∑ y : γ, funcIndicatorPoly (m := m) (n := n) R (next j) y) := by
      simp only [funcIndicatorPoly, algPHPPigeonPoly, sumEqOnePoly, mul_one]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    rw [hsum_eq]
    have h1 : ∃ P, NS.IsProof (algFPHP m n R) P (algPHPPigeonPoly i * 1) ∧
        NS.degree (algFPHP m n R) P ≤ (QueryDecisionTree.branch i next).depth := by
      refine ns_isProof_single_mul
        (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP i)) ?_
      have hd := totalDegree_algPHPPigeonPoly_le (m := m) (n := n) (R := R) i
      simp only [MvPolynomial.totalDegree_one, add_zero, QueryDecisionTree.depth]
      omega
    have h2 : ∃ P, NS.IsProof (algFPHP m n R) P
        (∑ j : Fin n, X (i, j) *
          (1 - ∑ y : γ, funcIndicatorPoly (m := m) (n := n) R (next j) y)) ∧
        NS.degree (algFPHP m n R) P ≤ (QueryDecisionTree.branch i next).depth := by
      refine ns_exists_isProof_finset_sum fun j _ => ?_
      obtain ⟨P, hP, hPd⟩ := ns_isProof_mul_left (X (i, j) : MvPolynomial (Fin m × Fin n) R)
        (MvPolynomial.totalDegree_X_le (i, j)) (ih j)
      have hlt := QueryDecisionTree.depth_next_lt i next j
      exact ⟨P, hP, hPd.trans (by omega)⟩
    exact ns_isProof_add h1 h2

private theorem exists_noncolliding_extension (hn : 2 ≤ n) (S : List (Fin (n + 1) × Fin n))
    (hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1))
    (a b : Fin (n + 1)) :
    ∃ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) ∧ ¬ pigeonQueryProblem n f (a, b) := by
  classical
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  let otherHole (j : Fin n) : Fin n := if j = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hother_ne : ∀ j : Fin n, otherHole j ≠ j := by
    intro j
    dsimp only [otherHole]
    split_ifs with hj
    · subst hj; exact h0.symm
    · exact Ne.symm hj
  let lookup (i : Fin (n + 1)) : Option (Fin n) := (S.find? fun p => decide (p.1 = i)).map Prod.snd
  have hlookup_mem : ∀ {i : Fin (n + 1)} {j : Fin n}, lookup i = some j → (i, j) ∈ S := by
    intro i j h
    simp only [lookup, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    have hpS := List.mem_of_find?_eq_some hp
    have hdec := List.find?_some hp
    have hpi : p.1 = i := of_decide_eq_true (by simpa using hdec)
    have hpeq : (i, p.2) = p := Prod.ext hpi.symm rfl
    rwa [hpeq]
  have hlookup_of_mem : ∀ p ∈ S, lookup p.1 = some p.2 := by
    intro p hp
    cases hl : lookup p.1 with
    | none =>
      simp only [lookup, Option.map_eq_none_iff] at hl
      have hfalse := List.find?_eq_none.mp hl p hp
      exact absurd (decide_eq_true rfl) hfalse
    | some j =>
      have hj : (p.1, j) ∈ S := hlookup_mem hl
      exact congrArg some ((hpinj (p.1, j) hj p hp).1 rfl)
  -- Define `f`: follow `lookup` on `dom(S)`, and separate `a` and `b` when `a ≠ b`.
  let f : Fin (n + 1) → Fin n := fun i =>
    match lookup i with
    | some j => j
    | none =>
      if i = a then
        match lookup b with
        | some jb => otherHole jb
        | none => ⟨0, by omega⟩
      else if i = b then
        match lookup a with
        | some ja => otherHole ja
        | none => ⟨1, by omega⟩
      else ⟨0, by omega⟩
  refine ⟨f, fun p hp => by simp [f, hlookup_of_mem p hp], fun ⟨hab, hfab⟩ => ?_⟩
  cases hla : lookup a with
  | some ja =>
    cases hlb : lookup b with
    | some jb =>
      have hfa : f a = ja := by simp [f, hla]
      have hfb : f b = jb := by simp [f, hlb]
      have hja : (a, ja) ∈ S := hlookup_mem hla
      have hjb : (b, jb) ∈ S := hlookup_mem hlb
      exact hab ((hpinj (a, ja) hja (b, jb) hjb).2 (hfa.symm.trans (hfab.trans hfb)))
    | none =>
      have hfa : f a = ja := by simp [f, hla]
      have hfb : f b = otherHole ja := by simp [f, hlb, hla, hab.symm]
      exact hother_ne ja (hfb.symm.trans (hfab.symm.trans hfa))
  | none =>
    cases hlb : lookup b with
    | some jb =>
      have hfa : f a = otherHole jb := by simp [f, hla, hlb]
      have hfb : f b = jb := by simp [f, hlb]
      exact hother_ne jb (hfa.symm.trans (hfab.trans hfb))
    | none =>
      have hfa : f a = ⟨0, by omega⟩ := by simp [f, hla, hlb]
      have hfb : f b = ⟨1, by omega⟩ := by simp [f, hlb, hla, hab.symm]
      exact h0 (hfa.symm.trans (hfab.trans hfb))

private theorem exists_ns_prod_mul_funcIndicatorPoly {γ : Type*} [DecidableEq γ] (hn : 2 ≤ n)
    (solPair : Fin (n + 1) × Fin (n + 1)) (y : γ) :
    ∀ (t : QueryDecisionTree (Fin (n + 1)) (Fin n) γ) (S : List (Fin (n + 1) × Fin n)),
      (∀ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) →
        t.eval f = y → pigeonQueryProblem n f solPair) →
      ∃ P, NS.IsProof (algFPHP (n + 1) n R) P
          ((S.map X).prod * funcIndicatorPoly (m := n + 1) (n := n) R t y) ∧
        NS.degree (algFPHP (n + 1) n R) P ≤ S.length + t.depth := by
  classical
  intro t
  induction t with
  | leaf out =>
    intro S hsound
    by_cases hout : out = y
    · subst hout
      simp only [funcIndicatorPoly, ↓reduceIte, mul_one, QueryDecisionTree.depth_leaf, add_zero]
      by_cases hconf_ex : ∃ p ∈ S, ∃ q ∈ S, (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
      · obtain ⟨p, hp, q, hq, hconf⟩ := hconf_ex
        have hpq_ne : p ≠ q := by
          rcases hconf with ⟨_, h2⟩ | ⟨h1, _⟩
          · intro h; exact h2 (congrArg Prod.snd h)
          · intro h; exact h1 (congrArg Prod.fst h)
        have hmem_ax : (X p * X q : MvPolynomial (Fin (n + 1) × Fin n) R) ∈
            algFPHP (n + 1) n R := by
          rcases hconf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [show q = (p.1, q.2) from Prod.ext h1.symm rfl]
            exact algPHPFunctionalityAxiom_mem_algFPHP p.1 h2
          · rw [show q = (q.1, p.2) from Prod.ext rfl h2.symm]
            exact algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h1 p.2)
        have hsub : ∀ r ∈ [p, q], r ∈ S := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption
        have hnd : ([p, q] : List (Fin (n + 1) × Fin n)).Nodup := by simp [hpq_ne]
        obtain ⟨cof, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
          (fun r : Fin (n + 1) × Fin n => (X r : MvPolynomial (Fin (n + 1) × Fin n) R))
          (fun r => MvPolynomial.totalDegree_X_le r) [p, q] S hnd hsub
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.length_cons, List.length_nil] at hqdeg hqeq
        rw [hqeq]
        refine ns_isProof_single_mul hmem_ax ?_
        have hd1 : (X p * X q : MvPolynomial (Fin (n + 1) × Fin n) R).totalDegree ≤ 2 := by
          total_degree
        omega
      · exfalso
        have hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1) := by
          intro p hp q hq
          constructor
          · intro h1; by_contra h2; exact hconf_ex ⟨p, hp, q, hq, Or.inl ⟨h1, h2⟩⟩
          · intro h2; by_contra h1; exact hconf_ex ⟨p, hp, q, hq, Or.inr ⟨h1, h2⟩⟩
        obtain ⟨f, hfS, hnot⟩ := exists_noncolliding_extension hn S hpinj solPair.1 solPair.2
        exact hnot (hsound f hfS rfl)
    · simp only [funcIndicatorPoly, hout, ↓reduceIte, mul_zero]
      exact ns_isProof_zero _ _
  | branch i next ih =>
    intro S hsound
    simp only [funcIndicatorPoly, Finset.mul_sum]
    refine ns_exists_isProof_finset_sum fun j _ => ?_
    have hlt := QueryDecisionTree.depth_next_lt i next j
    have heq : (S.map X).prod * (X (i, j) *
        funcIndicatorPoly (m := n + 1) (n := n) R (next j) y) =
        (((i, j) :: S).map X).prod *
          funcIndicatorPoly (m := n + 1) (n := n) R (next j) y := by
      simp only [List.map_cons, List.prod_cons]
      ring
    rw [heq]
    have hsound' : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ (i, j) :: S, f p.1 = p.2) →
        (next j).eval f = y → pigeonQueryProblem n f solPair := by
      intro f hf heval
      have hfi : f i = j := hf (i, j) (List.mem_cons_self ..)
      refine hsound f (fun p hp => hf p (List.mem_cons_of_mem _ hp)) ?_
      simpa [QueryDecisionTree.eval_branch, hfi] using heval
    obtain ⟨P, hP, hPd⟩ := ih j ((i, j) :: S) hsound'
    exact ⟨P, hP, hPd.trans (by simp; omega)⟩

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Pigeon(n + 1, n)`** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, §5]: for `2 ≤ n` and every commutative ring `R`, any black-box `PPAD`
reduction of depth `d` solving `pigeonQueryProblem n` induces a Nullstellensatz refutation of
`algFPHP (n + 1) n R` of degree at most `5 * d`. -/
theorem ns_refutableInDegree_algFPHP_of_ppad {n d : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) :
    NS.RefutableInDegree (algFPHP (n + 1) n R) (5 * d) := by
  let sys : TreeIndicatorSystem (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin n) R
      (algFPHP (n + 1) n R) :=
    { ind := fun t y => funcIndicatorPoly (m := n + 1) (n := n) R t y
      ind_leaf := fun _ _ => rfl
      ind_bind := fun t k c => funcIndicatorPoly_bind (m := n + 1) (n := n) (R := R) t k c
      totalDegree_le := fun t y =>
        totalDegree_funcIndicatorPoly_le (m := n + 1) (n := n) (R := R) t y
      one_sub_sum_ns := fun t =>
        one_sub_sum_funcIndicatorPoly_ns (m := n + 1) (n := n) (R := R) t }
  refine ppad_ns_refutation_of_joint_leaves sys red fun v bi bo solPair hcond => ?_
  have hdepth := depth_ppadJointTree_le red v
  obtain ⟨P, hP, hPd⟩ := exists_ns_prod_mul_funcIndicatorPoly (n := n) (R := R) hn solPair
    (bi, bo, solPair) (ppadJointTree red v) []
    (fun f _ hev => ppadJointTree_sound red v bi bo solPair hcond f hev)
  exact ⟨P, by simpa using hP, hPd.trans (by simpa using hdepth)⟩

/-! #### Sharp `n + 1` Nullstellensatz degree lower bound for `algFPHP` -/

private def IsFPHPMatch {m n : ℕ} (ρ : Finset (Fin m × Fin n)) : Prop :=
  ∀ p ∈ ρ, ∀ q ∈ ρ, (p.1 = q.1 ∨ p.2 = q.2) → p = q

private noncomputable def fphpMatchWeight {m : ℕ} (n : ℕ) (R : Type*) [CommRing R]
    (ρ : Finset (Fin m × Fin n)) : R :=
  open scoped Classical in
  if IsFPHPMatch ρ then ((n - ρ.card).factorial : R) else 0

private theorem isFPHPMatch_empty {m n : ℕ} : IsFPHPMatch (∅ : Finset (Fin m × Fin n)) :=
  fun _ hp => nomatch hp

private theorem isFPHPMatch_mono {m n : ℕ} {ρ₁ ρ₂ : Finset (Fin m × Fin n)}
    (h : IsFPHPMatch ρ₂) (hsub : ρ₁ ⊆ ρ₂) : IsFPHPMatch ρ₁ :=
  fun p hp q hq hor => h p (hsub hp) q (hsub hq) hor

private theorem card_ran_eq_of_isFPHPMatch {m n : ℕ} {ρ : Finset (Fin m × Fin n)}
    (hρ : IsFPHPMatch ρ) : (ρ.image Prod.snd).card = ρ.card :=
  Finset.card_image_of_injOn fun p hp q hq h => hρ p hp q hq (Or.inr h)

private theorem isFPHPMatch_insert_iff {m n : ℕ} {ρ : Finset (Fin m × Fin n)}
    {i : Fin m} {j : Fin n} (hρ : IsFPHPMatch ρ) (hi : i ∉ ρ.image Prod.fst) :
    IsFPHPMatch (insert (i, j) ρ) ↔ j ∉ ρ.image Prod.snd := by
  constructor
  · intro hins hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
    have heq := hins (i, p.2) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
      (Or.inr rfl)
    exact hi (Finset.mem_image.2 ⟨p, hp, (Prod.mk.inj heq).1.symm⟩)
  · intro hj p hp q hq hor
    rcases Finset.mem_insert.1 hp with rfl | hp' <;>
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · exfalso
      rcases hor with h1 | h2
      · exact hi (Finset.mem_image.2 ⟨q, hq', h1.symm⟩)
      · exact hj (Finset.mem_image.2 ⟨q, hq', h2.symm⟩)
    · exfalso
      rcases hor with h1 | h2
      · exact hi (Finset.mem_image.2 ⟨p, hp', h1⟩)
      · exact hj (Finset.mem_image.2 ⟨p, hp', h2⟩)
    · exact hρ p hp' q hq' hor

private noncomputable def nsFPHPMatchEval (m n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin m × Fin n) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * fphpMatchWeight n R μ.support
  map_add' p q := by
    classical
    have h1 : ∑ μ ∈ (p + q).support, (p + q).coeff μ * fphpMatchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, (p + q).coeff μ * fphpMatchWeight n R μ.support :=
      Finset.sum_subset support_add fun μ _ h => by rw [notMem_support_iff.1 h, zero_mul]
    have h2 : ∑ μ ∈ p.support, p.coeff μ * fphpMatchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, p.coeff μ * fphpMatchWeight n R μ.support :=
      Finset.sum_subset Finset.subset_union_left fun μ _ h => by
        rw [notMem_support_iff.1 h, zero_mul]
    have h3 : ∑ μ ∈ q.support, q.coeff μ * fphpMatchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, q.coeff μ * fphpMatchWeight n R μ.support :=
      Finset.sum_subset Finset.subset_union_right fun μ _ h => by
        rw [notMem_support_iff.1 h, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from (lcoeff R μ).map_add p q, add_mul]
  map_smul' r p := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [mem_support_iff] at hμ ⊢
      intro h0
      exact hμ (by simp [h0])
    have h1 : ∑ μ ∈ (r • p).support, (r • p).coeff μ * fphpMatchWeight n R μ.support =
        ∑ μ ∈ p.support, (r • p).coeff μ * fphpMatchWeight n R μ.support :=
      Finset.sum_subset hsub fun μ _ h => by rw [notMem_support_iff.1 h, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (r • p).coeff μ = r * p.coeff μ from (lcoeff R μ).map_smul r p, mul_assoc]

private theorem nsFPHPMatchEval_monomial {m n : ℕ} {R : Type*} [CommRing R]
    (μ : (Fin m × Fin n) →₀ ℕ) (c : R) :
    nsFPHPMatchEval m n R (monomial μ c) = c * fphpMatchWeight n R μ.support := by
  classical
  dsimp only [nsFPHPMatchEval, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ s ∈ (monomial μ c).support, (monomial μ c).coeff s * fphpMatchWeight n R s.support =
      ∑ s ∈ ({μ} : Finset ((Fin m × Fin n) →₀ ℕ)),
        (monomial μ c).coeff s * fphpMatchWeight n R s.support :=
    Finset.sum_subset support_monomial_subset fun s _ h => by
      rw [notMem_support_iff.1 h, zero_mul]
  rw [h1, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem nsFPHPMatchEval_one {m n : ℕ} {R : Type*} [CommRing R] :
    nsFPHPMatchEval m n R (1 : MvPolynomial (Fin m × Fin n) R) = (n.factorial : R) := by
  classical
  rw [show (1 : MvPolynomial (Fin m × Fin n) R) = monomial 0 1 from rfl,
    nsFPHPMatchEval_monomial, one_mul, Finsupp.support_zero, fphpMatchWeight,
    ite_eq_left isFPHPMatch_empty, Finset.card_empty, Nat.sub_zero]

private theorem fphp_support_add_single_eq {m n : ℕ} {k : ℕ} (hk : k ≠ 0)
    (v : Fin m × Fin n) (μ : (Fin m × Fin n) →₀ ℕ) :
    (Finsupp.single v k + μ).support = insert v μ.support := by
  classical
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte, true_or, iff_true]
    omega
  · simp [hvw, eq_comm]

private theorem nsFPHPMatchEval_boolAxiom_mul {m n : ℕ} {R : Type*} [CommRing R]
    (v : Fin m × Fin n) (P : MvPolynomial (Fin m × Fin n) R) :
    nsFPHPMatchEval m n R (boolAxiom v * P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : boolAxiom v * monomial μ c =
        monomial (Finsupp.single v 2 + μ) c - monomial (Finsupp.single v 1 + μ) c := by
      rw [boolAxiom, sq, sub_mul, mul_assoc, X, monomial_mul_monomial, one_mul,
        monomial_mul_monomial, one_mul, ← add_assoc, ← Finsupp.single_add]
    rw [hmul, map_sub, nsFPHPMatchEval_monomial, nsFPHPMatchEval_monomial,
      fphp_support_add_single_eq (by decide), fphp_support_add_single_eq one_ne_zero, sub_self]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem nsFPHPMatchEval_conflict_mul {m n : ℕ} {R : Type*} [CommRing R]
    {u v : Fin m × Fin n} (hne : u ≠ v) (hconf : u.1 = v.1 ∨ u.2 = v.2)
    (P : MvPolynomial (Fin m × Fin n) R) :
    nsFPHPMatchEval m n R (X u * X v * P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : X u * X v * monomial μ c =
        monomial (Finsupp.single u 1 + (Finsupp.single v 1 + μ)) c := by
      rw [X, X, mul_assoc, monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
    rw [hmul, nsFPHPMatchEval_monomial, fphp_support_add_single_eq one_ne_zero,
      fphp_support_add_single_eq one_ne_zero, fphpMatchWeight]
    have hnot : ¬ IsFPHPMatch (insert u (insert v μ.support)) := fun hm =>
      hne (hm u (Finset.mem_insert_self _ _) v
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hconf)
    rw [ite_eq_right hnot, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem fphp_card_support_le_degree {m n : ℕ} (μ : (Fin m × Fin n) →₀ ℕ) :
    μ.support.card ≤ μ.degree := by
  change μ.support.card ≤ μ.sum fun _ k => k
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

private theorem nsFPHPMatchEval_pigeonPoly_mul_monomial {m n : ℕ} {R : Type*} [CommRing R]
    (i : Fin m) {μ : (Fin m × Fin n) →₀ ℕ} (hdeg : μ.degree + 1 ≤ n) (c : R) :
    nsFPHPMatchEval m n R (algPHPPigeonPoly i * monomial μ c) = 0 := by
  classical
  have hmul : algPHPPigeonPoly i * monomial μ c =
      monomial μ c - ∑ j : Fin n, monomial (Finsupp.single (i, j) 1 + μ) c := by
    rw [algPHPPigeonPoly, sumEqOnePoly, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [X, monomial_mul_monomial, one_mul]
  rw [hmul, map_sub, map_sum, nsFPHPMatchEval_monomial]
  have hsum : ∑ j : Fin n, nsFPHPMatchEval m n R (monomial (Finsupp.single (i, j) 1 + μ) c) =
      c * ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsFPHPMatchEval_monomial, fphp_support_add_single_eq one_ne_zero]
  rw [hsum, ← mul_sub]
  suffices h : fphpMatchWeight n R μ.support -
      ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) = 0 by
    rw [h, mul_zero]
  by_cases hρ : IsFPHPMatch μ.support
  · by_cases hi : i ∈ μ.support.image Prod.fst
    · obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
      have hpeq : (i, p.2) = p := Prod.ext hpi.symm rfl
      have hsingle : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) =
          fphpMatchWeight n R μ.support := by
        rw [Finset.sum_eq_single p.2]
        · rw [hpeq, Finset.insert_eq_of_mem hp]
        · intro j _ hne
          rw [fphpMatchWeight]
          refine ite_eq_right fun hm => hne ?_
          have heq := hm (i, j) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
            (Or.inl hpi.symm)
          exact (Prod.mk.inj heq).2
        · intro hnot
          exact absurd (Finset.mem_univ p.2) hnot
      rw [hsingle, sub_self]
    · have hcard_lt : μ.support.card < n :=
        lt_of_le_of_lt (fphp_card_support_le_degree μ) (by omega)
      have hsum_free : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) =
          ∑ j ∈ (Finset.univ : Finset (Fin n)) \ μ.support.image Prod.snd,
            ((n - (μ.support.card + 1)).factorial : R) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjnot : j ∉ μ.support.image Prod.snd := (Finset.mem_sdiff.1 hj).2
          have hins : IsFPHPMatch (insert (i, j) μ.support) :=
            (isFPHPMatch_insert_iff hρ hi).2 hjnot
          have hnotmem : (i, j) ∉ μ.support := fun hmem =>
            hi (Finset.mem_image.2 ⟨(i, j), hmem, rfl⟩)
          rw [fphpMatchWeight, ite_eq_left hins, Finset.card_insert_of_notMem hnotmem]
        · intro j _ hnot
          have hjmem : j ∈ μ.support.image Prod.snd := by
            by_contra hjnot
            exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩)
          have hnotm : ¬ IsFPHPMatch (insert (i, j) μ.support) :=
            fun hm => ((isFPHPMatch_insert_iff hρ hi).1 hm) hjmem
          rw [fphpMatchWeight, ite_eq_right hnotm]
      rw [hsum_free, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, card_ran_eq_of_isFPHPMatch hρ, fphpMatchWeight,
        ite_eq_left hρ]
      have hfac : (n - μ.support.card) * (n - (μ.support.card + 1)).factorial =
          (n - μ.support.card).factorial := by
        have hsub : n - μ.support.card = (n - (μ.support.card + 1)) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hcast : ((n - μ.support.card : ℕ) : R) * ((n - (μ.support.card + 1)).factorial : R) =
          ((n - μ.support.card).factorial : R) := by
        rw [← Nat.cast_mul, hfac]
      rw [hcast, sub_self]
  · have hzero : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [fphpMatchWeight,
          ite_eq_right fun hm => hρ (isFPHPMatch_mono hm (Finset.subset_insert _ _))]
    rw [fphpMatchWeight, ite_eq_right hρ, hzero, sub_self]

private theorem one_le_totalDegree_algPHPPigeonPoly {m n : ℕ} {R : Type*} [CommRing R]
    [Nontrivial R] (hn : 0 < n) (i : Fin m) :
    1 ≤ (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  have hcoeff : (algPHPPigeonPoly (m := m) (n := n) (R := R) i).coeff
      (Finsupp.single (i, j₀) 1) = -1 := by
    simp only [algPHPPigeonPoly, sumEqOnePoly, AddMonoidAlgebra.coeff_sub_apply, coeff_one,
      coeff_sum, coeff_X]
    have h0ne : (0 : (Fin m × Fin n) →₀ ℕ) ≠ Finsupp.single (i, j₀) 1 := by
      intro h0
      have := congrArg (fun s : (Fin m × Fin n) →₀ ℕ => s (i, j₀)) h0
      simp at this
    rw [ite_eq_right h0ne, zero_sub]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left rfl
    · intro j _ hne
      refine ite_eq_right fun heq => hne ?_
      exact (Prod.mk.inj (Finsupp.single_left_injective one_ne_zero heq)).2
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  have hmem : Finsupp.single (i, j₀) 1 ∈
      (algPHPPigeonPoly (m := m) (n := n) (R := R) i).support := by
    rw [mem_support_iff, hcoeff]
    exact neg_ne_zero.2 one_ne_zero
  have hle : (Finsupp.single (i, j₀) 1).degree ≤
      (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree :=
    MvPolynomial.le_totalDegree hmem
  simpa only [Finsupp.degree_apply, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same] using hle

private theorem not_ns_refutableInDegree_algFPHP_of_factorial_ne_zero {m n : ℕ} {R : Type*}
    [CommRing R] (hn : 0 < n) (hfac : (n.factorial : R) ≠ 0) :
    ¬ NS.RefutableInDegree (algFPHP m n R) n := by
  have : Nontrivial R := ⟨⟨(n.factorial : R), 0, hfac⟩⟩
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have hzero : nsFPHPMatchEval m n R (∑ k : Fin (algFPHP m n R).length,
      (algFPHP m n R).get k * P k) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hPk : P k = 0
    · rw [hPk, mul_zero, map_zero]
    · have hk_deg := hdeg k hPk
      have hmem : (algFPHP m n R).get k ∈ algFPHP m n R := List.get_mem _ _
      rcases mem_algFPHP.1 hmem with hc | ⟨v, hv⟩
      · rcases mem_algFPHPConstraints.1 hc with ⟨i, hi⟩ | ⟨i, j, j', hjj', hfn⟩ |
            ⟨i, i', j, hii', hhl⟩
        · rw [← hi] at hk_deg ⊢
          have h1 := one_le_totalDegree_algPHPPigeonPoly (m := m) (n := n) (R := R) hn i
          classical
          rw [(P k).as_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun μ hμ => ?_
          have hμdeg : μ.degree ≤ (P k).totalDegree := MvPolynomial.le_totalDegree hμ
          exact nsFPHPMatchEval_pigeonPoly_mul_monomial i (by omega) ((P k).coeff μ)
        · rw [← hfn]
          exact nsFPHPMatchEval_conflict_mul (fun h => hjj'.ne (Prod.mk.inj h).2) (Or.inl rfl)
            (P k)
        · rw [← hhl]
          exact nsFPHPMatchEval_conflict_mul (fun h => hii'.ne (Prod.mk.inj h).1) (Or.inr rfl)
            (P k)
      · rw [← hv]
        exact nsFPHPMatchEval_boolAxiom_mul v (P k)
  rw [hP, nsFPHPMatchEval_one] at hzero
  exact hfac hzero

/-- **Linear `PPAD^{dt}` lower bound for `Pigeon(n + 1, n)`** [BeameEtAl1998, §§3–4]: for `2 ≤ n`,
every black-box `PPAD` reduction of depth `d` solving `pigeonQueryProblem n` satisfies
`n + 1 ≤ 5 * d`. -/
theorem pigeon_ppad_depth_lower_bound {n d : ℕ} (hn : 2 ≤ n)
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) : n + 1 ≤ 5 * d := by
  by_contra hlt
  have hle : 5 * d ≤ n := by omega
  have href := (ns_refutableInDegree_algFPHP_of_ppad hn ℚ red).mono (List.Subset.refl _) hle
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  exact not_ns_refutableInDegree_algFPHP_of_factorial_ne_zero (by omega) hfac href

/-- **Depth-`1` black-box `PPP` upper bound for `Pigeon(n + 1, n)`**: `pigeonQueryProblem n` lies
in `PPP^{dt}` with query depth `1`, witnessing `PPP^{dt} ⊄ PPAD^{dt}` together with
`pigeon_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPPReduction_pigeon (n : ℕ) :
    Nonempty (BlackBoxPPPReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) 1) := by
  refine ⟨⟨n + 1, Nat.succ_pos n,
    fun u => .branch u fun j => .leaf j.succ,
    fun u v => .leaf (u, v),
    fun _ => QueryDecisionTree.depth_branch_le fun _ => le_rfl,
    fun _ _ => by simp, ?_⟩⟩
  intro f u v h
  rcases h with h0 | ⟨hne, hcoll⟩
  · exfalso
    exact Fin.succ_ne_zero (f u) h0
  · exact ⟨hne, Fin.succ_injective _ hcoll⟩

end PigeonSeparation

/-! ### 3. `PPA_3^{dt} ⊄ PPA^{dt}` via `Mod3Tseitin` and `NS(𝔽₂)` -/

section Mod3Separation

variable {σ R : Type*} [CommRing R]

private noncomputable def boolIndicatorPoly {γ : Type*} [DecidableEq γ] (R : Type*) [CommRing R] :
    QueryDecisionTree σ Bool γ → γ → MvPolynomial σ R
  | .leaf out, y => if out = y then 1 else 0
  | .branch v next, y =>
      X v * boolIndicatorPoly R (next true) y + (1 - X v) * boolIndicatorPoly R (next false) y

private theorem boolIndicatorPoly_bind {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁]
    [DecidableEq γ₂] (t : QueryDecisionTree σ Bool γ₁)
    (k : γ₁ → QueryDecisionTree σ Bool γ₂) (c : γ₂) :
    boolIndicatorPoly R (t.bind k) c =
      ∑ a : γ₁, boolIndicatorPoly R t a * boolIndicatorPoly R (k a) c := by
  induction t with
  | leaf out =>
    simp only [QueryDecisionTree.bind, boolIndicatorPoly]
    rw [Finset.sum_eq_single out]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ out) h
  | branch v next ih =>
    simp only [QueryDecisionTree.bind, boolIndicatorPoly, ih, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

private theorem sum_boolIndicatorPoly {γ : Type*} [Fintype γ] [DecidableEq γ]
    (t : QueryDecisionTree σ Bool γ) :
    ∑ y : γ, boolIndicatorPoly R t y = 1 := by
  induction t with
  | leaf out =>
    simp only [boolIndicatorPoly]
    rw [Finset.sum_eq_single out]
    · simp
    · intro y _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ out) h
  | branch v next ih =>
    simp only [boolIndicatorPoly, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    ring

private theorem boolIndicatorPoly_map_decide {γ : Type*} [Finite γ] [DecidableEq γ]
    (t : QueryDecisionTree σ Bool γ) (x : γ) :
    boolIndicatorPoly R (t.map fun y => decide (y = x)) true = boolIndicatorPoly R t x := by
  let _ := Fintype.ofFinite γ
  have hmap : t.map (fun y => decide (y = x)) = t.bind fun y => .leaf (decide (y = x)) := by
    induction t with
    | leaf _ => rfl
    | branch q next ih => simp [QueryDecisionTree.map, QueryDecisionTree.bind, ih]
  rw [hmap, boolIndicatorPoly_bind]
  rw [Finset.sum_eq_single x]
  · simp [boolIndicatorPoly]
  · intro y _ hne; simp [boolIndicatorPoly, hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private theorem two_eq_zero_mvPoly {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    (2 : MvPolynomial σ K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (σ := σ)), h2, map_zero]

private def treeLeaves {γ : Type*} [DecidableEq γ] : QueryDecisionTree σ Bool γ → Finset γ
  | .leaf c => {c}
  | .branch _ next => treeLeaves (next true) ∪ treeLeaves (next false)

private theorem boolIndicatorPoly_eq_zero_of_notMem_treeLeaves {γ : Type*} [DecidableEq γ]
    (t : QueryDecisionTree σ Bool γ) (c : γ) (hc : c ∉ treeLeaves t) :
    boolIndicatorPoly R t c = 0 := by
  induction t with
  | leaf out =>
    have hne : out ≠ c := fun h => hc (by simp [treeLeaves, h])
    simp [boolIndicatorPoly, hne]
  | branch v next ih =>
    have h1 : c ∉ treeLeaves (next true) := fun h => hc (Finset.mem_union_left _ h)
    have h2 : c ∉ treeLeaves (next false) := fun h => hc (Finset.mem_union_right _ h)
    simp [boolIndicatorPoly, ih true h1, ih false h2]

private theorem sum_treeLeaves_boolIndicatorPoly {γ : Type*} [DecidableEq γ]
    (t : QueryDecisionTree σ Bool γ) :
    ∑ c ∈ treeLeaves t, boolIndicatorPoly R t c = 1 := by
  induction t with
  | leaf out => simp [treeLeaves, boolIndicatorPoly]
  | branch v next ih =>
    have hs1 : ∑ c ∈ treeLeaves (.branch v next), boolIndicatorPoly R (next true) c = 1 := by
      rw [← ih true]
      symm
      exact Finset.sum_subset Finset.subset_union_left fun c _ hc =>
        boolIndicatorPoly_eq_zero_of_notMem_treeLeaves (next true) c hc
    have hs2 : ∑ c ∈ treeLeaves (.branch v next), boolIndicatorPoly R (next false) c = 1 := by
      rw [← ih false]
      symm
      exact Finset.sum_subset Finset.subset_union_right fun c _ hc =>
        boolIndicatorPoly_eq_zero_of_notMem_treeLeaves (next false) c hc
    simp only [boolIndicatorPoly, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]
    ring

private noncomputable def litFactor (R : Type*) [CommRing R] (p : σ × Bool) : MvPolynomial σ R :=
  if p.2 then X p.1 else 1 - X p.1

private theorem totalDegree_litFactor_le (p : σ × Bool) :
    (litFactor R p).totalDegree ≤ 1 := by
  unfold litFactor
  split_ifs <;> total_degree

private theorem clause_toBoolPoly_eq_prod_litFactor (c : Clause σ) :
    c.toBoolPoly R = ((c.map fun l => (l.1, !l.2)).map (litFactor R)).prod := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.map_cons, List.map_cons, List.prod_cons, ih]
    congr 1
    obtain ⟨v, b⟩ := l
    cases b <;> simp [Literal.truthPoly, litFactor]

private theorem exists_ns_prod_mul_boolIndicatorPoly [Fintype σ] {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) {γ : Type*} [DecidableEq γ] {φ : CNF σ}
    (hnd : ∀ cl ∈ φ, (cl.map Prod.fst).Nodup) (c : Clause σ) (y : γ) :
    ∀ (t : QueryDecisionTree σ Bool γ) (S : List (σ × Bool)),
      (∀ x : σ → Bool, (∀ p ∈ S, x p.1 = p.2) → t.eval x = y → cnfQueryProblem φ x c) →
      ∃ P, NS.IsProof (φ.toBoolPolys K ++ boolAxioms σ K) P
          ((S.map (litFactor K)).prod * boolIndicatorPoly K t y) ∧
        NS.degree (φ.toBoolPolys K ++ boolAxioms σ K) P ≤ S.length + t.depth := by
  classical
  intro t
  induction t with
  | leaf out =>
    intro S hsound
    by_cases hout : out = y
    · subst hout
      simp only [boolIndicatorPoly, ↓reduceIte, mul_one, QueryDecisionTree.depth_leaf, add_zero]
      by_cases hinc : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
      · obtain ⟨v, ht, hf⟩ := hinc
        have hsub : ∀ p ∈ [(v, true), (v, false)], p ∈ S := fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        have hnd2 : ([(v, true), (v, false)] : List (σ × Bool)).Nodup := by simp
        obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset (litFactor K)
          (totalDegree_litFactor_le (R := K)) [(v, true), (v, false)] S hnd2 hsub
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.length_cons, List.length_nil] at hqdeg hqeq
        have hbool_eq : litFactor K (v, true) * litFactor K (v, false) = boolAxiom v := by
          simp only [litFactor, ↓reduceIte, Bool.false_eq_true, boolAxiom]
          have h2p : (2 : MvPolynomial σ K) = 0 := two_eq_zero_mvPoly h2
          linear_combination -X v ^ 2 * h2p + X v * h2p
        rw [hqeq, hbool_eq]
        refine ns_isProof_single_mul
          (List.mem_append_right _ (boolAxiom_mem_boolAxioms v)) ?_
        have hd1 := totalDegree_boolAxiom_le (R := K) v
        omega
      · push Not at hinc
        let x₀ : σ → Bool := fun v => decide ((v, true) ∈ S)
        have hx₀ : ∀ p ∈ S, x₀ p.1 = p.2 := by
          intro ⟨v, b⟩ hp
          cases b
          · simp only [x₀, decide_eq_false_iff_not]
            intro ht; exact hinc v ht hp
          · simp [x₀, hp]
        have hc_mem : c ∈ φ := (hsound x₀ hx₀ rfl).1
        have hlits : ∀ l ∈ c, (l.1, !l.2) ∈ S := by
          intro ⟨v, b⟩ hl
          by_contra hnot
          let x₁ : σ → Bool := fun w => if w = v then b else x₀ w
          have hx₁ : ∀ p ∈ S, x₁ p.1 = p.2 := by
            intro ⟨w, bw⟩ hp
            dsimp only [x₁]
            split_ifs with hw
            · subst hw
              cases b <;> cases bw
              · rfl
              · exact absurd hp hnot
              · exact absurd hp hnot
              · rfl
            · exact hx₀ (w, bw) hp
          have hev_true : c.eval x₁ = true :=
            (Clause.eval_eq_true_iff x₁ c).mpr ⟨(v, b), hl, by simp [x₁]⟩
          have hev_false : c.eval x₁ = false := (hsound x₁ hx₁ rfl).2
          rw [hev_true] at hev_false
          exact Bool.noConfusion hev_false
        let L₁ : List (σ × Bool) := c.map fun l => (l.1, !l.2)
        have hL₁_nd : L₁.Nodup := by
          have hfst : (L₁.map Prod.fst).Nodup := by
            simpa only [L₁, List.map_map, Function.comp_def] using hnd c hc_mem
          exact List.Nodup.of_map Prod.fst hfst
        have hL₁_sub : ∀ p ∈ L₁, p ∈ S := by
          intro p hp
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
          exact hlits l hl
        obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset (litFactor K)
          (totalDegree_litFactor_le (R := K)) L₁ S hL₁_nd hL₁_sub
        rw [hqeq, ← clause_toBoolPoly_eq_prod_litFactor]
        refine ns_isProof_single_mul
          (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)) ?_
        have hd1 := Clause.totalDegree_toBoolPoly_le (R := K) c
        simp only [L₁, List.length_map] at hqdeg
        omega
    · simp only [boolIndicatorPoly, hout, ↓reduceIte, mul_zero]
      exact ns_isProof_zero _ _
  | branch v next ih =>
    intro S hsound
    simp only [boolIndicatorPoly, mul_add]
    have hbranch : ∀ b : Bool,
        ∃ P, NS.IsProof (φ.toBoolPolys K ++ boolAxioms σ K) P
            ((((v, b) :: S).map (litFactor K)).prod * boolIndicatorPoly K (next b) y) ∧
          NS.degree (φ.toBoolPolys K ++ boolAxioms σ K) P ≤
            S.length + (QueryDecisionTree.branch v next).depth := by
      intro b
      have hlt := QueryDecisionTree.depth_next_lt v next b
      obtain ⟨P, hP, hPd⟩ := ih b ((v, b) :: S) fun x hx heval => by
        have hxv : x v = b := hx (v, b) (List.mem_cons_self ..)
        exact hsound x (fun p hp => hx p (List.mem_cons_of_mem _ hp))
          (by simpa [QueryDecisionTree.eval_branch, hxv] using heval)
      exact ⟨P, hP, hPd.trans (by simp only [List.length_cons]; omega)⟩
    have ht_eq : (S.map (litFactor K)).prod * (X v * boolIndicatorPoly K (next true) y) =
        (((v, true) :: S).map (litFactor K)).prod * boolIndicatorPoly K (next true) y := by
      simp only [List.map_cons, List.prod_cons, litFactor, ↓reduceIte]; ring
    have hf_eq : (S.map (litFactor K)).prod * ((1 - X v) * boolIndicatorPoly K (next false) y) =
        (((v, false) :: S).map (litFactor K)).prod * boolIndicatorPoly K (next false) y := by
      simp only [List.map_cons, List.prod_cons, litFactor, Bool.false_eq_true, ↓reduceIte]; ring
    rw [ht_eq, hf_eq]
    exact ns_isProof_add (hbranch true) (hbranch false)

private theorem ppa_sum_defect_eq_one {K : Type*} [CommRing K] (h2 : (2 : K) = 0) {n : ℕ}
    (hn : 0 < n) (L : Fin n → Fin n → MvPolynomial σ K) :
    ∑ w : Fin n, ((if w = ⟨0, hn⟩ then (1 : MvPolynomial σ K) else 0) +
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w) = 1 := by
  classical
  have h1 : ∑ w : Fin n, (if w = ⟨0, hn⟩ then (1 : MvPolynomial σ K) else 0) = 1 := by simp
  have h2s : ∑ w : Fin n, ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w = 0 := by
    let g (w u : Fin n) : MvPolynomial σ K := if w < u then L w u * L u w else 0
    have hpt : ∀ w u : Fin n, (if u ≠ w then L w u * L u w else 0) = g w u + g u w := fun w u => by
      by_cases hwu : w = u
      · subst hwu; simp [g]
      · rcases lt_or_gt_of_ne hwu with hlt | hgt
        · simp [g, hlt, not_lt.mpr hlt.le, hlt.ne']
        · simp [g, hgt, not_lt.mpr hgt.le, hgt.ne, mul_comm]
    have hdouble : ∑ w : Fin n, ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
        ∑ w : Fin n, ∑ u : Fin n, (g w u + g u w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => hpt w u
    rw [hdouble]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun w u => g u w)]
    have h2p : (2 : MvPolynomial σ K) = 0 := two_eq_zero_mvPoly h2
    linear_combination (∑ x : Fin n, ∑ y : Fin n, g x y) * h2p
  rw [Finset.sum_add_distrib, h1, h2s, add_zero]

private theorem char2_bool_parity_combine {K α : Type*} [CommRing K] (h2 : (2 : K) = 0)
    [DecidableEq α] {w v₀ : α} (p₁ p₂ : MvPolynomial σ K) :
    (p₁ * (p₂ * (if ((true != true) == decide (w ≠ v₀)) = true then
        (1 : MvPolynomial σ K) else 0) +
      (1 - p₂) * (if ((true != false) == decide (w ≠ v₀)) = true then 1 else 0)) +
    (1 - p₁) * (p₂ * (if ((false != true) == decide (w ≠ v₀)) = true then 1 else 0) +
      (1 - p₂) * (if ((false != false) == decide (w ≠ v₀)) = true then 1 else 0))) =
    (if w = v₀ then 1 else 0) + p₁ + p₂ := by
  have h2p : (2 : MvPolynomial σ K) = 0 := two_eq_zero_mvPoly h2
  by_cases hw : w = v₀
  · simp only [hw, ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
    change p₁ * (p₂ * 1 + (1 - p₂) * 0) + (1 - p₁) * (p₂ * 0 + (1 - p₂) * 1) = 1 + p₁ + p₂
    linear_combination (p₁ * p₂ - p₁ - p₂) * h2p
  · simp only [hw, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, zero_add]
    change p₁ * (p₂ * 0 + (1 - p₂) * 1) + (1 - p₁) * (p₂ * 1 + (1 - p₂) * 0) = p₁ + p₂
    linear_combination -(p₁ * p₂) * h2p

private theorem ppa_leafCheck_ind {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    [DecidableEq σ] {n : ℕ} (v₀ w : Fin n)
    (nbr₁ nbr₂ : Fin n → QueryDecisionTree σ Bool (Fin n))
    (decode : Fin n → QueryDecisionTree σ Bool (Clause σ))
    (e₁Tree : Fin n → QueryDecisionTree σ Bool Bool)
    (e₂Tree : Fin n → Fin n → QueryDecisionTree σ Bool Bool) (c : Clause σ) :
    boolIndicatorPoly K
      ((nbr₁ w).bind fun v₁ => (nbr₂ w).bind fun v₂ => (e₁Tree v₁).bind fun e₁ =>
        (e₂Tree v₁ v₂).bind fun e₂ =>
          (decode w).map fun c' => (((e₁ != e₂) == decide (w ≠ v₀)), c')) (true, c) =
      (∑ v₁ : Fin n, ∑ v₂ : Fin n,
        boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
          ((if w = v₀ then 1 else 0) + boolIndicatorPoly K (e₁Tree v₁) true +
            boolIndicatorPoly K (e₂Tree v₁ v₂) true)) *
        boolIndicatorPoly K (decode w) c := by
  have hmap_ind : ∀ (b : Bool),
      boolIndicatorPoly K ((decode w).map fun c' => (b, c')) (true, c) =
        (if b = true then (1 : MvPolynomial σ K) else 0) *
          boolIndicatorPoly K (decode w) c := by
    intro b
    generalize decode w = t
    induction t with
    | leaf out =>
      cases b <;> by_cases hout : out = c <;>
        simp [QueryDecisionTree.map, boolIndicatorPoly, hout]
    | branch v next ih =>
      cases b <;> simp [QueryDecisionTree.map, boolIndicatorPoly, ih]
  rw [boolIndicatorPoly_bind]
  simp_rw [boolIndicatorPoly_bind, hmap_ind, Fintype.sum_bool]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  have he1f : boolIndicatorPoly K (e₁Tree v₁) false = 1 - boolIndicatorPoly K (e₁Tree v₁) true := by
    have h := sum_boolIndicatorPoly (R := K) (e₁Tree v₁)
    rw [Fintype.sum_bool] at h
    linear_combination h
  have he2f : boolIndicatorPoly K (e₂Tree v₁ v₂) false =
      1 - boolIndicatorPoly K (e₂Tree v₁ v₂) true := by
    have h := sum_boolIndicatorPoly (R := K) (e₂Tree v₁ v₂)
    rw [Fintype.sum_bool] at h
    linear_combination h
  rw [he1f, he2f]
  have hcomb := char2_bool_parity_combine h2 (w := w) (v₀ := v₀)
    (boolIndicatorPoly K (e₁Tree v₁) true)
    (boolIndicatorPoly K (e₂Tree v₁ v₂) true)
  linear_combination
    boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
      boolIndicatorPoly K (decode w) c * hcomb

private theorem ppa_defect_eq_sum_leafCheck {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    [DecidableEq σ] {n : ℕ} (v₀ w : Fin n)
    (nbr₁ nbr₂ : Fin n → QueryDecisionTree σ Bool (Fin n))
    (decode : Fin n → QueryDecisionTree σ Bool (Clause σ)) :
    let listsTree (u z : Fin n) : QueryDecisionTree σ Bool Bool :=
      (nbr₁ u).bind fun a => if a = z then .leaf true else (nbr₂ u).map fun b => decide (b = z)
    let L (u z : Fin n) : MvPolynomial σ K := boolIndicatorPoly K (listsTree u z) true
    let e₁Tree (v₁ : Fin n) : QueryDecisionTree σ Bool Bool :=
      if v₁ = w then .leaf false else listsTree v₁ w
    let e₂Tree (v₁ v₂ : Fin n) : QueryDecisionTree σ Bool Bool :=
      if v₂ = w ∨ v₂ = v₁ then .leaf false else listsTree v₂ w
    let leafCheck : QueryDecisionTree σ Bool (Bool × Clause σ) :=
      (nbr₁ w).bind fun v₁ => (nbr₂ w).bind fun v₂ => (e₁Tree v₁).bind fun e₁ =>
        (e₂Tree v₁ v₂).bind fun e₂ =>
          (decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)
    (if w = v₀ then (1 : MvPolynomial σ K) else 0) +
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
      ∑ c ∈ treeLeaves (decode w), boolIndicatorPoly K leafCheck (true, c) := by
  classical
  intro listsTree L e₁Tree e₂Tree leafCheck
  have hL_expand : ∀ u : Fin n, L w u =
      boolIndicatorPoly K (nbr₁ w) u +
        ∑ v₁ ∈ Finset.univ.filter (fun v₁ => v₁ ≠ u),
          boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) u := by
    intro u
    dsimp only [L, listsTree]
    rw [boolIndicatorPoly_bind, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hself : boolIndicatorPoly K (nbr₁ w) u *
        boolIndicatorPoly K (if u = u then .leaf true
          else (nbr₂ w).map fun b => decide (b = u)) true =
        boolIndicatorPoly K (nbr₁ w) u := by
      simp [boolIndicatorPoly]
    rw [hself]
    congr 1
    refine Finset.sum_congr (by ext v₁; simp [Finset.mem_erase]) fun v₁ hv₁ => ?_
    have hne : v₁ ≠ u := (Finset.mem_filter.mp hv₁).2
    simp [hne, boolIndicatorPoly_map_decide]
  have hsumE : ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
      ∑ v₁ : Fin n, ∑ v₂ : Fin n,
        boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
          (boolIndicatorPoly K (e₁Tree v₁) true + boolIndicatorPoly K (e₂Tree v₁ v₂) true) := by
    have h1 : ∑ v₁ : Fin n, ∑ v₂ : Fin n,
        boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
          boolIndicatorPoly K (e₁Tree v₁) true =
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), boolIndicatorPoly K (nbr₁ w) u * L u w := by
      have hinner : ∀ v₁ : Fin n,
          ∑ v₂ : Fin n,
            boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
              boolIndicatorPoly K (e₁Tree v₁) true =
          boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (e₁Tree v₁) true := fun v₁ => by
        calc ∑ v₂ : Fin n,
                boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
                  boolIndicatorPoly K (e₁Tree v₁) true
            = boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (e₁Tree v₁) true *
                ∑ v₂ : Fin n, boolIndicatorPoly K (nbr₂ w) v₂ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [sum_boolIndicatorPoly, mul_one]
      simp_rw [hinner]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = w
      · simp [hu, e₁Tree, boolIndicatorPoly]
      · simp [hu, e₁Tree, L]
    have h2e : ∑ v₁ : Fin n, ∑ v₂ : Fin n,
        boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
          boolIndicatorPoly K (e₂Tree v₁ v₂) true =
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ w),
          (∑ v₁ ∈ Finset.univ.filter (fun v₁ => v₁ ≠ u),
            boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) u) * L u w := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = w
      · simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun v₁ _ => by simp [e₂Tree, boolIndicatorPoly]
      · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        by_cases hv₁ : v₁ = u
        · simp [hv₁, e₂Tree, boolIndicatorPoly]
        · have hnot : ¬ (u = w ∨ u = v₁) := by tauto
          simp [hv₁, hnot, e₂Tree, L]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_mul, ← hL_expand u]
  have hones : ∑ v₁ : Fin n, ∑ v₂ : Fin n,
      boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ = 1 := by
    simp_rw [← Finset.mul_sum, sum_boolIndicatorPoly, mul_one, sum_boolIndicatorPoly]
  dsimp only [leafCheck]
  simp_rw [ppa_leafCheck_ind h2 v₀ w nbr₁ nbr₂ decode e₁Tree e₂Tree,
    ← Finset.mul_sum, sum_treeLeaves_boolIndicatorPoly, mul_one]
  rw [hsumE]
  have hconst : (if w = v₀ then (1 : MvPolynomial σ K) else 0) =
      ∑ v₁ : Fin n, ∑ v₂ : Fin n,
        boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂ *
          (if w = v₀ then 1 else 0) := by
    calc (if w = v₀ then (1 : MvPolynomial σ K) else 0)
        = 1 * (if w = v₀ then (1 : MvPolynomial σ K) else 0) := (one_mul _).symm
      _ = (∑ v₁ : Fin n, ∑ v₂ : Fin n,
            boolIndicatorPoly K (nbr₁ w) v₁ * boolIndicatorPoly K (nbr₂ w) v₂) *
            (if w = v₀ then 1 else 0) := by rw [hones]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
  conv_lhs => rw [hconst]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₂ _ => by ring

/-- **General `PPA^{dt}` to `NS(char 2)` simulation** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, Theorem 4 & §5.2]: over any commutative ring `K` of characteristic
`2` (in particular `ZMod 2`), for any CNF formula `φ` on a finite variable type `σ` whose clauses
have pairwise distinct variables, any black-box `PPA` reduction of depth `d` solving
`cnfQueryProblem φ` compiles to an `NS(K)` refutation of `φ.toBoolPolys K ++ boolAxioms σ K` of
degree at most `7 * d`. -/
theorem ns_refutableInDegree_cnf_of_ppa [Fintype σ] {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {φ : CNF σ} (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool (Clause σ) (cnfQueryProblem φ) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms σ K) (7 * d) := by
  classical
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  let listsTree (u w : Fin red.numVerts) : QueryDecisionTree σ Bool Bool :=
    (red.nbr₁ u).bind fun a =>
      if a = w then .leaf true else (red.nbr₂ u).map fun b => decide (b = w)
  let L (u w : Fin red.numVerts) : MvPolynomial σ K :=
    boolIndicatorPoly K (listsTree u w) true
  let defect (w : Fin red.numVerts) : MvPolynomial σ K :=
    (if w = v₀ then 1 else 0) + ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w
  have hsum_defect : ∑ w : Fin red.numVerts, defect w = 1 :=
    ppa_sum_defect_eq_one h2 red.numVerts_pos L
  have hdef_ns : ∀ w : Fin red.numVerts,
      ∃ P, NS.IsProof (φ.toBoolPolys K ++ boolAxioms σ K) P (defect w) ∧
        NS.degree (φ.toBoolPolys K ++ boolAxioms σ K) P ≤ 7 * d := by
    intro w
    let e₁Tree (v₁ : Fin red.numVerts) : QueryDecisionTree σ Bool Bool :=
      if v₁ = w then .leaf false else listsTree v₁ w
    let e₂Tree (v₁ v₂ : Fin red.numVerts) : QueryDecisionTree σ Bool Bool :=
      if v₂ = w ∨ v₂ = v₁ then .leaf false else listsTree v₂ w
    let leafCheck : QueryDecisionTree σ Bool (Bool × Clause σ) :=
      (red.nbr₁ w).bind fun v₁ =>
        (red.nbr₂ w).bind fun v₂ =>
          (e₁Tree v₁).bind fun e₁ =>
            (e₂Tree v₁ v₂).bind fun e₂ =>
              (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)
    have hdepth_lists : ∀ u z, (listsTree u z).depth ≤ 2 * d := fun u z => by
      have h1 := red.nbr₁_depth u
      have h2l := QueryDecisionTree.depth_bind_le (red.nbr₁ u)
        (fun a => if a = z then .leaf true else (red.nbr₂ u).map fun b => decide (b = z))
        (d₂ := d) fun a => by split_ifs <;> simp [red.nbr₂_depth]
      exact h2l.trans (by omega)
    have hdepth_leafCheck : leafCheck.depth ≤ 7 * d := by
      have hd_dec : ∀ b : Bool, ((red.decode w).map fun c => (b, c)).depth ≤ d := fun _ =>
        (QueryDecisionTree.depth_map _ _).le.trans (red.decode_depth w)
      have hd_e2 : ∀ v₁ v₂ e₁,
          ((e₂Tree v₁ v₂).bind fun e₂ =>
            (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)).depth ≤ 3 * d :=
        fun v₁ v₂ e₁ => by
          have he2 : (e₂Tree v₁ v₂).depth ≤ 2 * d := by
            dsimp only [e₂Tree]; split_ifs
            · simp
            · exact hdepth_lists v₂ w
          have hb := QueryDecisionTree.depth_bind_le (e₂Tree v₁ v₂)
            (fun e₂ => (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c))
            (d₂ := d) fun _ => hd_dec _
          exact hb.trans (by omega)
      have hd_e1 : ∀ v₁ v₂,
          ((e₁Tree v₁).bind fun e₁ =>
            (e₂Tree v₁ v₂).bind fun e₂ =>
              (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)).depth ≤ 5 * d :=
        fun v₁ v₂ => by
          have he1 : (e₁Tree v₁).depth ≤ 2 * d := by
            dsimp only [e₁Tree]; split_ifs
            · simp
            · exact hdepth_lists v₁ w
          have hb := QueryDecisionTree.depth_bind_le (e₁Tree v₁) _ (d₂ := 3 * d) (hd_e2 v₁ v₂)
          exact hb.trans (by omega)
      have hd_n2 : ∀ v₁,
          ((red.nbr₂ w).bind fun v₂ =>
            (e₁Tree v₁).bind fun e₁ =>
              (e₂Tree v₁ v₂).bind fun e₂ =>
                (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)).depth ≤ 6 * d :=
        fun v₁ => by
          have h2d := red.nbr₂_depth w
          have hb := QueryDecisionTree.depth_bind_le (red.nbr₂ w) _ (d₂ := 5 * d) (hd_e1 v₁)
          exact hb.trans (by omega)
      have h1 := red.nbr₁_depth w
      have hb := QueryDecisionTree.depth_bind_le (red.nbr₁ w) _ (d₂ := 6 * d) hd_n2
      exact hb.trans (by omega)
    have hdef_eq_sum : defect w = ∑ c ∈ treeLeaves (red.decode w),
        boolIndicatorPoly K leafCheck (true, c) :=
      ppa_defect_eq_sum_leafCheck h2 v₀ w red.nbr₁ red.nbr₂ red.decode
    rw [hdef_eq_sum]
    refine ns_exists_isProof_finset_sum fun c _ => ?_
    have hsound : ∀ x : σ → Bool, (∀ p ∈ ([] : List (σ × Bool)), x p.1 = p.2) →
        leafCheck.eval x = (true, c) → cnfQueryProblem φ x c := by
      intro x _ hev
      simp only [leafCheck, QueryDecisionTree.eval_bind, QueryDecisionTree.eval_map,
        Prod.mk.injEq] at hev
      obtain ⟨hpar, hc_eq⟩ := hev
      rw [← hc_eq]
      refine red.sound x w ?_
      have hlists_eval : ∀ u z, (listsTree u z).eval x =
          decide ((red.nbr₁ u).eval x = z ∨ (red.nbr₂ u).eval x = z) := fun u z => by
        dsimp only [listsTree]
        simp only [QueryDecisionTree.eval_bind]
        by_cases h1 : (red.nbr₁ u).eval x = z
        · simp [h1]
        · simp [h1]
      have he1_eval : (e₁Tree ((red.nbr₁ w).eval x)).eval x =
          decide (w ≠ (red.nbr₁ w).eval x ∧
            ((red.nbr₁ w).eval x = (red.nbr₁ w).eval x ∨
              (red.nbr₂ w).eval x = (red.nbr₁ w).eval x) ∧
            ((red.nbr₁ ((red.nbr₁ w).eval x)).eval x = w ∨
              (red.nbr₂ ((red.nbr₁ w).eval x)).eval x = w)) := by
        dsimp only [e₁Tree]
        by_cases h1 : (red.nbr₁ w).eval x = w
        · simp [h1]
        · simp [h1, hlists_eval, Ne.symm h1]
      have he2_eval : (e₂Tree ((red.nbr₁ w).eval x) ((red.nbr₂ w).eval x)).eval x =
          (decide (w ≠ (red.nbr₂ w).eval x ∧
            ((red.nbr₁ w).eval x = (red.nbr₂ w).eval x ∨
              (red.nbr₂ w).eval x = (red.nbr₂ w).eval x) ∧
            ((red.nbr₁ ((red.nbr₂ w).eval x)).eval x = w ∨
              (red.nbr₂ ((red.nbr₂ w).eval x)).eval x = w)) &&
            decide ((red.nbr₂ w).eval x ≠ (red.nbr₁ w).eval x)) := by
        dsimp only [e₂Tree]
        by_cases h2e : (red.nbr₂ w).eval x = w ∨ (red.nbr₂ w).eval x = (red.nbr₁ w).eval x
        · rcases h2e with h | h <;> simp [h]
        · push Not at h2e
          simp [h2e.1, h2e.2, hlists_eval, Ne.symm h2e.1]
      rw [he1_eval, he2_eval] at hpar
      exact hpar
    obtain ⟨P, hP, hPd⟩ :=
      exists_ns_prod_mul_boolIndicatorPoly h2 hnd c (true, c) leafCheck [] hsound
    exact ⟨P, by simpa using hP, hPd.trans (by simpa using hdepth_leafCheck)⟩
  obtain ⟨P, hP, hPd⟩ := ns_exists_isProof_finset_sum (s := Finset.univ) (fun w _ => hdef_ns w)
  exact ⟨P, hsum_defect ▸ hP, hPd⟩

/-- **Cut-based `PPA^{dt}` lower bound for `Mod₃`-Tseitin formulas** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, Theorem 4 & §5.2]: on any connected multigraph with at least `2`
vertices and any `ZMod 3` charge `χ`, every black-box `PPA` reduction of depth `d` solving
`cnfQueryProblem (CNF.mod3TseitinFormula ends χ)` satisfies
`Multigraph.minBalancedCut ends ≤ 7 * d`. -/
theorem mod3Tseitin_ppa_depth_lower_bound {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {d : ℕ}
    (red : BlackBoxPPAReduction (E × Fin 2) Bool (Clause (E × Fin 2))
      (cnfQueryProblem (CNF.mod3TseitinFormula ends χ)) d) :
    Multigraph.minBalancedCut ends ≤ 7 * d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 : (3 : ZMod 2) ≠ 0 := by
    change (1 : ZMod 2) ≠ 0
    exact one_ne_zero
  have hns := @ns_refutableInDegree_cnf_of_ppa (E × Fin 2) inferInstance (ZMod 2)
    (inferInstance : Field (ZMod 2)).toCommRing h2 _
    (fun c hc => CNF.nodup_vars_of_mem_mod3TseitinFormula hc) d red
  exact Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree hG hV2 h3 hns

/-- **Linear `PPA^{dt}` lower bound on constant-degree expanders**: for every `n ≥ 2`, there is a
connected multigraph on `Fin n` with at most `120 * n` edges and max degree `≤ 120` whose
`Mod₃`-Tseitin CNF requires black-box `PPA` depth `d` satisfying `n ≤ 126000 * d`. -/
theorem exists_expander_mod3Tseitin_ppa_depth_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ m ≤ 120 * n, ∃ ends : Fin m → Sym2 (Fin n),
      (∀ v, (Multigraph.incidence ends v).card ≤ 120) ∧
      (Multigraph.toSimpleGraph ends).Connected ∧
      ∀ {d : ℕ},
        BlackBoxPPAReduction (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2))
          (cnfQueryProblem (CNF.mod3TseitinFormula ends
            (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0))) d →
        n ≤ 126000 * d := by
  obtain ⟨m, hm, ends, hdeg, hconn, hcut⟩ := Multigraph.exists_expander n hn
  refine ⟨m, hm, ends, hdeg, hconn, fun {d} red => ?_⟩
  have hle := mod3Tseitin_ppa_depth_lower_bound hconn (by simpa using hn)
    (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0) red
  have hle' : (n : ℕ∞) ≤ (126000 * d : ℕ) :=
    hcut.trans ((mul_le_mul_right hle 18000).trans_eq (by push_cast; ring))
  exact Nat.cast_le.mp hle'

/-- Query a finite list of edges `(e, 0), (e, 1)` to reconstruct their `ZMod 3` values and detect
any forbidden `(true, true)` pair, using at most `2 * edges.length` queries. -/
private def queryEdgeList {E : Type*} (edges : List E) :
    QueryDecisionTree (E × Fin 2) Bool (List (E × Bool × Bool)) :=
  match edges with
  | [] => .leaf []
  | e :: rest =>
      .branch (e, 0) fun b0 =>
        .branch (e, 1) fun b1 =>
          (queryEdgeList rest).map fun xs => (e, b0, b1) :: xs

private theorem depth_queryEdgeList {E : Type*} (edges : List E) :
    (queryEdgeList edges).depth ≤ 2 * edges.length := by
  induction edges with
  | nil => simp [queryEdgeList]
  | cons e rest ih =>
    simp only [queryEdgeList, List.length_cons]
    have hb : (QueryDecisionTree.branch (e, 0) fun b0 =>
        QueryDecisionTree.branch (e, 1) fun b1 =>
          (queryEdgeList rest).map fun xs => (e, b0, b1) :: xs).depth ≤
        (2 * rest.length + 1) + 1 :=
      QueryDecisionTree.depth_branch_le fun _ =>
        QueryDecisionTree.depth_branch_le fun _ => by
          rw [QueryDecisionTree.depth_map]; exact ih
    omega

private theorem eval_queryEdgeList {E : Type*} (edges : List E) (x : E × Fin 2 → Bool) :
    (queryEdgeList edges).eval x = edges.map fun e => (e, x (e, 0), x (e, 1)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih => simp [queryEdgeList, ih]

/-- **Constant-depth canonical degree-`3` black-box `PPA_3` upper bound for `Mod₃`-Tseitin**: on
any multigraph on `Fin n` (`n ≥ 1`) with max vertex degree at most `k` and unit charge at vertex
`0`, `cnfQueryProblem (CNF.mod3TseitinFormula ends χ)` admits a `BlackBoxPPA3Reduction` (with
fixed degree `3`, `Fin 3` ports) of query depth at most `2 * k`. Combined with
`exists_expander_mod3Tseitin_ppa_depth_lower_bound`, this witnesses `PPA_3^{dt} ⊄ PPA^{dt}`
(`240` vs `Ω(n)`). -/
theorem exists_blackBoxPPA3Reduction_mod3Tseitin {n m k : ℕ} (hn : 1 ≤ n)
    (ends : Fin m → Sym2 (Fin n)) (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) :
    Nonempty (BlackBoxPPA3Reduction (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2))
      (cnfQueryProblem (CNF.mod3TseitinFormula ends
        (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0))) (2 * k)) := by
  classical
  let χ : Fin n → ZMod 3 := fun v => if v = ⟨0, by omega⟩ then 1 else 0
  let incList (v : Fin n) : List (Fin m) := (Multigraph.incidence ends v).toList
  have hinc_len : ∀ v, (incList v).length ≤ k := fun v => by
    simpa [incList] using hk v
  have hinc_nodup : ∀ v, (incList v).Nodup := fun v => Finset.nodup_toList _
  have hmem_inc_iff : ∀ v e, e ∈ Multigraph.incidence ends v ↔ ¬ (ends e).IsDiag ∧ v ∈ ends e :=
    fun v e => by rw [Multigraph.mem_incidence, and_comm]
  let otherEnd (v : Fin n) (e : Fin m) : Fin n :=
    if h : v ∈ ends e then h.other else v
  have hother_spec : ∀ {v : Fin n} {e : Fin m} (he : e ∈ Multigraph.incidence ends v),
      otherEnd v e ≠ v ∧ e ∈ Multigraph.incidence ends (otherEnd v e) ∧
        otherEnd (otherEnd v e) e = v ∧ otherEnd v e ∈ ends e := by
    intro v e he
    have ⟨hnd, hv⟩ := (hmem_inc_iff v e).mp he
    have hoth_mem : hv.other ∈ ends e := by
      have h : hv.other ∈ s(v, hv.other) := Sym2.mem_mk_right _ _
      rwa [Sym2.other_spec hv] at h
    have hne : hv.other ≠ v := by
      intro h
      have hs := Sym2.other_spec hv
      rw [h] at hs
      exact hnd (hs ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hoth_eq : otherEnd v e = hv.other := by simp [otherEnd, hv]
    refine ⟨by rwa [hoth_eq], (hmem_inc_iff _ e).mpr ⟨hnd, hoth_eq ▸ hoth_mem⟩, ?_,
      hoth_eq ▸ hoth_mem⟩
    simp only [hoth_eq, otherEnd, hoth_mem, ↓reduceDIte]
    exact sym2_other_other hnd hv hoth_mem
  -- Expand each vertex `v : Fin n` into a degree-`3` chain of `M = max 1 k` slots `(v, t)`:
  -- port `0` carries incident edge `t`, port `1` links to `(v, t - 1)` port `2`, and port `2`
  -- links to `(v, t + 1)` port `1` carrying the telescoping charge balance `χ v - ∑_{i ≤ t} w_i`.
  let M : ℕ := max 1 k
  have hM_pos : 0 < M := by omega
  have hk_le_M : k ≤ M := le_max_right 1 k
  have hnum_pos : 0 < n * M := Nat.mul_pos hn hM_pos
  let enc (v : Fin n) (t : Fin M) : Fin (n * M) := ⟨v.val * M + t.val, by nlinarith [v.isLt,
      t.isLt]⟩
  let decV (u : Fin (n * M)) : Fin n := ⟨u.val / M, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩
  let decT (u : Fin (n * M)) : Fin M := ⟨u.val % M, Nat.mod_lt u.val hM_pos⟩
  have hdecV_enc : ∀ (v : Fin n) (t : Fin M), decV (enc v t) = v := fun v t => by
    ext
    dsimp only [decV, enc]
    rw [Nat.mul_comm v.val M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt t.isLt, add_zero]
  have hdecT_enc : ∀ (v : Fin n) (t : Fin M), decT (enc v t) = t := fun v t => by
    ext
    dsimp only [decT, enc]
    rw [Nat.mul_comm v.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  have henc_dec : ∀ u : Fin (n * M), enc (decV u) (decT u) = u := fun u => by
    ext
    dsimp only [enc, decV, decT]
    rw [Nat.mul_comm (u.val / M) M, Nat.div_add_mod]
  have henc_zero : ∀ (v : Fin n) (t : Fin M),
      enc v t = (⟨0, hnum_pos⟩ : Fin (n * M)) ↔ v.val = 0 ∧ t.val = 0 := fun v t => by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp only [enc] at hv
      have ht0 : t.val = 0 := by omega
      have hvm : v.val * M = 0 := by omega
      exact ⟨(Nat.mul_eq_zero.mp hvm).resolve_right (by omega), ht0⟩
    · rintro ⟨hv0, ht0⟩
      ext
      dsimp only [enc]
      rw [hv0, ht0, zero_mul, add_zero]
  let decode3 (b0 b1 : Bool) : ZMod 3 := if b0 then 1 else if b1 then 2 else 0
  let evalPrefixWeight (v : Fin n) (bits : List (Fin m × Bool × Bool)) : ZMod 3 :=
    (bits.map fun ⟨e, b0, b1⟩ => modQIncSign 3 ends v e * decode3 b0 b1).sum
  let prefixSum (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
    (((incList v).take r).map fun e =>
      modQIncSign 3 ends v e * decode3 (x (e, 0)) (x (e, 1))).sum
  let edgeWt (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
    if hr : r < (incList v).length then
      let e := (incList v).get ⟨r, hr⟩
      modQIncSign 3 ends v e * decode3 (x (e, 0)) (x (e, 1))
    else 0
  have heval_prefix : ∀ (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool),
      evalPrefixWeight v ((queryEdgeList ((incList v).take r)).eval x) = prefixSum v r x := by
    intro v r x
    rw [eval_queryEdgeList]
    simp only [evalPrefixWeight, prefixSum, List.map_map, Function.comp_def]
  have hprefix_zero : ∀ (v : Fin n) (x : Fin m × Fin 2 → Bool), prefixSum v 0 x = 0 := by
    intro v x
    simp [prefixSum]
  have hprefix_succ : ∀ (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool),
      prefixSum v (r + 1) x = prefixSum v r x + edgeWt v r x := by
    intro v r x
    dsimp only [prefixSum, edgeWt]
    rw [List.take_add_one]
    by_cases hr : r < (incList v).length
    · rw [List.getElem?_eq_getElem hr]
      simp [hr]
    · rw [List.getElem?_eq_none (by omega)]
      simp [hr]
  have hprefix_M : ∀ (v : Fin n) (x : Fin m × Fin 2 → Bool),
      prefixSum v M x = ∑ e ∈ Multigraph.incidence ends v,
        modQIncSign 3 ends v e * decode3 (x (e, 0)) (x (e, 1)) := by
    intro v x
    have htake : (incList v).take M = incList v :=
      List.take_of_length_le ((hinc_len v).trans hk_le_M)
    dsimp only [prefixSum]
    rw [htake, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  let portTarget (u : Fin (n * M)) (j : Fin 3) :
      QueryDecisionTree (Fin m × Fin 2) Bool (Fin (n * M) × Fin 3) :=
    let v := decV u
    let t := decT u
    match j with
    | ⟨0, _⟩ =>
      if ht : t.val < (incList v).length then
        let e := (incList v).get ⟨t.val, ht⟩
        let w := otherEnd v e
        let j' : Fin M := ⟨(incList w).idxOf e, lt_of_lt_of_le
          (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr
            (hother_spec (Finset.mem_toList.mp (List.get_mem (incList v) ⟨t.val, ht⟩))).2.1))
          ((hinc_len w).trans hk_le_M)⟩
        .leaf (enc w j', 0)
      else .leaf (u, 0)
    | ⟨1, _⟩ =>
      if ht : 0 < t.val then .leaf (enc v ⟨t.val - 1, by omega⟩, 2) else .leaf (u, 1)
    | ⟨2, _⟩ =>
      if ht : t.val + 1 < M then .leaf (enc v ⟨t.val + 1, ht⟩, 1) else .leaf (u, 2)
  let portWeight (u : Fin (n * M)) (j : Fin 3) :
      QueryDecisionTree (Fin m × Fin 2) Bool (ZMod 3) :=
    let v := decV u
    let t := decT u
    match j with
    | ⟨0, _⟩ =>
      if ht : t.val < (incList v).length then
        let e := (incList v).get ⟨t.val, ht⟩
        .branch (e, 0) fun b0 => .branch (e, 1) fun b1 =>
          .leaf (modQIncSign 3 ends v e * decode3 b0 b1)
      else .leaf 0
    | ⟨1, _⟩ =>
      if ht : 0 < t.val then
        (queryEdgeList ((incList v).take t.val)).map fun bits => -(χ v - evalPrefixWeight v bits)
      else .leaf 0
    | ⟨2, _⟩ =>
      if ht : t.val + 1 < M then
        (queryEdgeList ((incList v).take (t.val + 1))).map fun bits => χ v - evalPrefixWeight v bits
      else .leaf 0
  let localAssign (bits : List (Fin m × Bool × Bool)) : Fin m × Fin 2 → Bool := fun p =>
    match bits.find? fun t => decide (t.1 = p.1) with
    | some (_, b0, b1) => if p.2 = 0 then b0 else b1
    | none => false
  let findLocalClause (v : Fin n) (bits : List (Fin m × Bool × Bool)) : Clause (Fin m × Fin 2) :=
    let xLocal := localAssign bits
    match (CNF.mod3TseitinFormula ends χ).find? fun c =>
        c.all (fun ⟨⟨e, _⟩, _⟩ => decide (e ∈ Multigraph.incidence ends v)) && !c.eval xLocal with
    | some c => c
    | none => []
  let decode (u : Fin (n * M)) : QueryDecisionTree (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2)) :=
    (queryEdgeList (incList (decV u))).map (findLocalClause (decV u))
  refine ⟨⟨n * M, hnum_pos, portTarget, portWeight, decode, ?_, ?_, ?_, ?_⟩⟩
  · intro u j
    fin_cases j <;> dsimp only [portTarget] <;> split_ifs <;> simp
  · intro u j
    fin_cases j
    · dsimp only [portWeight]
      split_ifs with ht
      · have hk1 : 1 ≤ k := by
          have := hinc_len (decV u)
          omega
        exact (QueryDecisionTree.depth_branch_le (d := 1) fun _ =>
          QueryDecisionTree.depth_branch_le (d := 0) fun _ => le_rfl).trans (by omega)
      · simp
    · dsimp only [portWeight]
      split_ifs
      · rw [QueryDecisionTree.depth_map]
        have hlen : ((incList (decV u)).take (decT u).val).length ≤ k := by
          simp only [List.length_take]
          have := hinc_len (decV u)
          omega
        exact (depth_queryEdgeList _).trans (by omega)
      · simp
    · dsimp only [portWeight]
      split_ifs
      · rw [QueryDecisionTree.depth_map]
        have hlen : ((incList (decV u)).take ((decT u).val + 1)).length ≤ k := by
          simp only [List.length_take]
          have := hinc_len (decV u)
          omega
        exact (depth_queryEdgeList _).trans (by omega)
      · simp
  · intro u
    dsimp only [decode]
    rw [QueryDecisionTree.depth_map]
    exact (depth_queryEdgeList (incList (decV u))).trans (by
      have := hinc_len (decV u)
      omega)
  · intro x u hdiv
    set v : Fin n := decV u
    set t : Fin M := decT u
    have hu_enc : u = enc v t := (henc_dec u).symm
    let activeWeight (u' : Fin (n * M)) (j : Fin 3) : ZMod 3 :=
      let tgt := (portTarget u' j).eval x
      let c := (portWeight u' j).eval x
      if tgt ≠ (u', j) ∧ (portTarget tgt.1 tgt.2).eval x = (u', j) ∧
          (portWeight tgt.1 tgt.2).eval x = -c then c else 0
    have hact0 : activeWeight u 0 = edgeWt v t.val x := by
      dsimp only [activeWeight]
      by_cases ht : t.val < (incList v).length
      · let e := (incList v).get ⟨t.val, ht⟩
        have he_mem : e ∈ Multigraph.incidence ends v :=
          Finset.mem_toList.mp (List.get_mem (incList v) ⟨t.val, ht⟩)
        obtain ⟨hne_wv, he_w, hback, hw_ends⟩ := hother_spec he_mem
        let w := otherEnd v e
        let j' : Fin M := ⟨(incList w).idxOf e, lt_of_lt_of_le
          (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr he_w))
          ((hinc_len w).trans hk_le_M)⟩
        have hj'_lt : j'.val < (incList w).length :=
          List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr he_w)
        have hge : (incList w)[j'.val]'hj'_lt = e := List.getElem_idxOf hj'_lt
        have htgt : (portTarget u 0).eval x = (enc w j', 0) := by
          simp [portTarget, v, t, ht, e, w, j']
        have hwt : (portWeight u 0).eval x =
            modQIncSign 3 ends v e * decode3 (x (e, 0)) (x (e, 1)) := by
          simp [portWeight, v, t, ht, e]
        have hne_pair : (enc w j', (0 : Fin 3)) ≠ (u, 0) := fun h => by
          have h1 : enc w j' = u := (Prod.mk.inj h).1
          have := congrArg decV h1
          rw [hdecV_enc] at this
          exact hne_wv this
        have hback_tgt : (portTarget (enc w j') 0).eval x = (u, 0) := by
          simp only [portTarget, List.get_eq_getElem, hdecV_enc, hdecT_enc, hj'_lt, ↓reduceDIte,
            QueryDecisionTree.eval_leaf, Prod.mk.injEq, and_true]
          rw [hu_enc]
          have hidx : (incList v).idxOf ((incList v).get ⟨t.val, ht⟩) = t.val := by
            rw [List.get_eq_getElem]
            exact (hinc_nodup v).idxOf_getElem t.val ht
          congr 1
          · simpa only [hge] using hback
          · ext
            dsimp only
            simp only [hge]
            dsimp only [w]
            rw [hback]
            exact hidx
        have hv_ends : v ∈ ends e := ((hmem_inc_iff v e).mp he_mem).2
        have hback_wt : (portWeight (enc w j') 0).eval x = - (portWeight u 0).eval x := by
          rw [hwt]
          simp only [portWeight, List.get_eq_getElem, hdecV_enc, hdecT_enc, hj'_lt, ↓reduceDIte,
            QueryDecisionTree.eval_branch, QueryDecisionTree.eval_leaf]
          simp only [hge]
          rw [modQIncSign_other_eq_neg 3 hne_wv.symm hv_ends hw_ends, neg_mul]
        rw [htgt, hback_tgt, hback_wt, ite_eq_left ⟨hne_pair, rfl, rfl⟩, hwt]
        simp only [edgeWt, ht, ↓reduceDIte, e]
      · have htgt : (portTarget u 0).eval x = (u, 0) := by simp [portTarget, v, t, ht]
        simp [htgt, edgeWt, ht]
    have hact1 : activeWeight u 1 = if 0 < t.val then -(χ v - prefixSum v t.val x) else 0 := by
      dsimp only [activeWeight]
      by_cases ht : 0 < t.val
      · let t' : Fin M := ⟨t.val - 1, by omega⟩
        have ht'_succ : t'.val + 1 < M := by
          dsimp only [t']
          omega
        have htgt : (portTarget u 1).eval x = (enc v t', 2) := by
          simp [portTarget, v, t, ht, t']
        have hwt : (portWeight u 1).eval x = -(χ v - prefixSum v t.val x) := by
          simp only [portWeight, v, t, ht, ↓reduceDIte, QueryDecisionTree.eval_map, heval_prefix]
        have hne_pair : (enc v t', (2 : Fin 3)) ≠ (u, 1) := fun h => by
          have := (Prod.mk.inj h).2
          exact absurd this (by decide)
        have hback_tgt : (portTarget (enc v t') 2).eval x = (u, 1) := by
          simp only [portTarget, hdecV_enc, hdecT_enc, ht'_succ, ↓reduceDIte,
            QueryDecisionTree.eval_leaf, Prod.mk.injEq, and_true]
          rw [hu_enc]
          congr 1
          ext
          dsimp only [t']
          omega
        have hback_wt : (portWeight (enc v t') 2).eval x = - (portWeight u 1).eval x := by
          simp only [portWeight, hdecV_enc, hdecT_enc, ht'_succ, ↓reduceDIte,
            QueryDecisionTree.eval_map, heval_prefix, hwt, neg_neg]
          have hidx : t'.val + 1 = t.val := by
            dsimp only [t']
            omega
          rw [hidx]
        rw [htgt, hback_tgt, hback_wt, ite_eq_left ⟨hne_pair, rfl, rfl⟩, ite_eq_left ht, hwt]
      · have htgt : (portTarget u 1).eval x = (u, 1) := by simp [portTarget, t, ht]
        simp [htgt, ht]
    have hact2 : activeWeight u 2 = if t.val + 1 < M then χ v - prefixSum v (t.val + 1) x else 0 :=
        by
      dsimp only [activeWeight]
      by_cases ht : t.val + 1 < M
      · let t' : Fin M := ⟨t.val + 1, ht⟩
        have ht'_pos : 0 < t'.val := by
          dsimp only [t']
          omega
        have htgt : (portTarget u 2).eval x = (enc v t', 1) := by
          simp [portTarget, v, t, ht, t']
        have hwt : (portWeight u 2).eval x = χ v - prefixSum v (t.val + 1) x := by
          simp only [portWeight, v, t, ht, ↓reduceDIte, QueryDecisionTree.eval_map, heval_prefix]
        have hne_pair : (enc v t', (1 : Fin 3)) ≠ (u, 2) := fun h => by
          have := (Prod.mk.inj h).2
          exact absurd this (by decide)
        have hback_tgt : (portTarget (enc v t') 1).eval x = (u, 2) := by
          simp only [portTarget, hdecV_enc, hdecT_enc, ht'_pos, ↓reduceDIte,
            QueryDecisionTree.eval_leaf, Prod.mk.injEq, and_true]
          rw [hu_enc]
          rfl
        have hback_wt : (portWeight (enc v t') 1).eval x = - (portWeight u 2).eval x := by
          rw [hwt]
          simp only [portWeight, hdecV_enc, hdecT_enc, ht'_pos, ↓reduceDIte,
            QueryDecisionTree.eval_map, heval_prefix]
          rfl
        rw [htgt, hback_tgt, hback_wt, ite_eq_left ⟨hne_pair, rfl, rfl⟩, ite_eq_left ht, hwt]
      · have htgt : (portTarget u 2).eval x = (u, 2) := by simp [portTarget, t, ht]
        simp [htgt, ht]
    have hdiv3 : activeWeight u 0 + activeWeight u 1 + activeWeight u 2 ≠
        (if u = ⟨0, hnum_pos⟩ then (1 : ZMod 3) else 0) := by
      simpa only [Fin.sum_univ_three, activeWeight] using hdiv
    rw [hact0, hact1, hact2] at hdiv3
    have hne_prefixM : prefixSum v M x ≠ χ v := by
      have hsucc_t := hprefix_succ v t.val x
      by_cases ht0 : 0 < t.val
      · have hu_ne0 : u ≠ ⟨0, hnum_pos⟩ := fun h => by
          rw [hu_enc, henc_zero] at h
          omega
        simp only [ht0, ↓reduceIte, hu_ne0] at hdiv3
        by_cases htm : t.val + 1 < M
        · simp only [htm, ↓reduceIte] at hdiv3
          exfalso
          apply hdiv3
          rw [hsucc_t]
          ring
        · simp only [htm, ↓reduceIte, add_zero] at hdiv3
          have htM : t.val + 1 = M := by omega
          intro heq
          apply hdiv3
          have : prefixSum v t.val x + edgeWt v t.val x = χ v := by rw [← hsucc_t, htM, heq]
          linear_combination this
      · have ht_eq0 : t.val = 0 := by omega
        have hu0_iff : u = ⟨0, hnum_pos⟩ ↔ v = ⟨0, by omega⟩ := by
          rw [hu_enc, henc_zero, Fin.ext_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, ht_eq0⟩⟩
        have hexp : (if u = ⟨0, hnum_pos⟩ then (1 : ZMod 3) else 0) = χ v := by
          dsimp only [χ]
          by_cases hv0 : v = ⟨0, by omega⟩
          · rw [ite_eq_left (hu0_iff.mpr hv0), ite_eq_left hv0]
          · rw [ite_eq_right (fun h => hv0 (hu0_iff.mp h)), ite_eq_right hv0]
        simp only [ht0, ↓reduceIte, add_zero, hexp] at hdiv3
        by_cases htm : t.val + 1 < M
        · simp only [htm, ↓reduceIte] at hdiv3
          exfalso
          apply hdiv3
          rw [ht_eq0] at hsucc_t ⊢
          rw [hsucc_t, hprefix_zero, zero_add]
          ring
        · simp only [htm, ↓reduceIte, add_zero] at hdiv3
          have hM1 : M = 1 := by omega
          rw [hM1, show (1 : ℕ) = 0 + 1 from rfl, hprefix_succ, hprefix_zero, zero_add]
          simpa [ht_eq0] using hdiv3
    have hne_sum : ∑ e ∈ Multigraph.incidence ends v,
        modQIncSign 3 ends v e *
          (if x (e, 0) then (1 : ZMod 3) else if x (e, 1) then 2 else 0) ≠ χ v := by
      simpa only [← hprefix_M v x, decode3] using hne_prefixM
    obtain ⟨c₀, hc₀_mem, hc₀_loc, hc₀_eval⟩ :=
      CNF.exists_local_falsified_clause_mod3TseitinFormula x v hne_sum
    dsimp only [decode]
    rw [QueryDecisionTree.eval_map, eval_queryEdgeList]
    let bits := (incList v).map fun e => (e, x (e, 0), x (e, 1))
    let xLocal := localAssign bits
    have hxLocal_eq : ∀ e ∈ Multigraph.incidence ends v, ∀ i : Fin 2,
        xLocal (e, i) = x (e, i) := by
      intro e he i
      have heL : e ∈ incList v := Finset.mem_toList.mpr he
      have hex : ∃ t ∈ bits, decide (t.1 = e) = true :=
        ⟨(e, x (e, 0), x (e, 1)), List.mem_map.mpr ⟨e, heL, rfl⟩, by simp⟩
      cases hf : bits.find? fun t => decide (t.1 = e) with
      | none =>
        rw [List.find?_eq_none] at hf
        obtain ⟨t, ht, hte⟩ := hex
        exact absurd hte (by simp [hf t ht])
      | some t =>
        have ht_mem := List.mem_of_find?_eq_some hf
        have hdec := List.find?_some hf
        have ht_eq : t.1 = e := of_decide_eq_true (by simpa using hdec)
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp ht_mem
        dsimp at ht_eq
        subst ht_eq
        fin_cases i <;> simp [xLocal, localAssign, hf]
    have hlocal_eval_eq : ∀ c : Clause (Fin m × Fin 2),
        (∀ l ∈ c, l.1.1 ∈ Multigraph.incidence ends v) → c.eval xLocal = c.eval x := by
      intro c hc
      induction c with
      | nil => rfl
      | cons l c ih =>
        have hl : l.1.1 ∈ Multigraph.incidence ends v := hc l (List.mem_cons_self ..)
        have hlv : xLocal l.1 = x l.1 := hxLocal_eq l.1.1 hl l.1.2
        simp only [Clause.eval_cons, Literal.eval, hlv,
          ih fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')]
    let pred (c : Clause (Fin m × Fin 2)) : Bool :=
      c.all (fun ⟨⟨e, _⟩, _⟩ => decide (e ∈ Multigraph.incidence ends v)) && !c.eval xLocal
    have hpred_c₀ : pred c₀ = true := by
      simp only [pred, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      have hloc' : ∀ l ∈ c₀, l.1.1 ∈ Multigraph.incidence ends v := fun ⟨⟨e, j⟩, pol⟩ hl =>
        hc₀_loc e j pol hl
      exact ⟨fun ⟨⟨e, j⟩, pol⟩ hl => hc₀_loc e j pol hl, (hlocal_eval_eq c₀ hloc').trans hc₀_eval⟩
    change cnfQueryProblem (CNF.mod3TseitinFormula ends χ) x
      (match (CNF.mod3TseitinFormula ends χ).find? pred with | some c => c | none => [])
    cases hf : (CNF.mod3TseitinFormula ends χ).find? pred with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hpred_c₀ (by simp [hf c₀ hc₀_mem])
    | some c =>
      have hc_mem := List.mem_of_find?_eq_some hf
      have hc_pred := List.find?_some hf
      simp only [pred, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hc_pred
      have hloc_c : ∀ l ∈ c, l.1.1 ∈ Multigraph.incidence ends v := fun ⟨⟨e, j⟩, pol⟩ hl =>
        hc_pred.1 ⟨⟨e, j⟩, pol⟩ hl
      exact ⟨hc_mem, (hlocal_eval_eq c hloc_c).symm.trans hc_pred.2⟩

end Mod3Separation

end Cslib.Complexity
