/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Query
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.FunctionalPigeonhole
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
  black-box `PPA` reduction on `2 * (2 * m + 1)` vertices (`exists_blackBoxPPAReduction_lonely`),
  while every black-box `PPAD` reduction solving `Lonely_{2m+1}` has query depth `d` satisfying
  `m ≤ 5 * d` (`lonely_ppad_depth_lower_bound`), proved by compiling `PPAD^{dt}` to `NS(ℚ)`
  refutations of `lonelyPolys m ℚ` of degree `≤ 5 * d + 1`
  (`ns_refutableInDegree_lonelyPolys_of_ppad`).
- **`PPP^{dt} ⊄ PPAD^{dt}`**: the function-oracle pigeonhole problem `Pigeon(n+1, n)` admits a
  depth-`1` black-box `PPP` reduction on `n + 1` vertices (`exists_blackBoxPPPReduction_pigeon`),
  while every black-box `PPAD` reduction solving `Pigeon(n+1, n)` (`n ≥ 2`) has query depth `d`
  satisfying `n + 1 ≤ 5 * d` (`pigeon_ppad_depth_lower_bound`), proved by compiling `PPAD^{dt}` to
  `NS(ℚ)` refutations of `algFPHP (n + 1) n ℚ` (`ns_refutableInDegree_algFPHP_of_ppad`) and
  applying `NS.not_refutableInDegree_algFPHP` [BeameEtAl1996].
- **`PPA_3^{dt} ⊄ PPA^{dt}`**: any black-box `PPA` reduction of depth `d` solving a CNF search
  problem `φ` with duplicate-free clause variables compiles to an `NS(𝔽₂)` refutation of degree at
  most `7 * d` (`ns_refutableInDegree_cnf_of_ppa`). Applied to `CNF.mod3TseitinFormula` on
  `Multigraph.exists_expander` (`(3 : ZMod 2) ≠ 0`), `Mod3Tseitin` admits a constant-depth
  (`≤ 240`) canonical degree-`3` black-box `PPA_3` reduction on `n * max 1 k` vertices
  (`exists_blackBoxPPA3Reduction_mod3Tseitin`, whose totality is proved in
  `BlackBoxPPA3Reduction.exists_solution`), while every black-box `PPA` reduction requires depth
  `d` satisfying `n ≤ 126000 * d` (`exists_expander_mod3Tseitin_ppa_depth_lower_bound`).

## Main definitions

- `Cslib.Complexity.BlackBoxPPADReduction`, `Cslib.Complexity.BlackBoxPPAReduction`,
  `Cslib.Complexity.BlackBoxPPPReduction`, `Cslib.Complexity.BlackBoxPPA3Reduction`: black-box
  query reductions to `EndOfLine`, `Leaf`, `Pigeon`, and canonical degree-`3` `Mod3Flow`.
- `Cslib.Complexity.BlackBoxPPA3Reduction.activeWeight`: oriented `ZMod 3` port weight on a
  reciprocated `BlackBoxPPA3Reduction` edge.
- `Cslib.Complexity.lonelyQueryProblem`, `Cslib.Complexity.pigeonQueryProblem`,
  `Cslib.Complexity.cnfQueryProblem`: the three black-box total search problems.

## Main results

- `Cslib.Complexity.BlackBoxPPA3Reduction.sum_activeWeight_eq_zero`,
  `Cslib.Complexity.BlackBoxPPA3Reduction.exists_solution`: totality of `BlackBoxPPA3Reduction`.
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

namespace BlackBoxPPA3Reduction

/-- The active oriented `ZMod 3` weight on port `(u, j)` under `oracle`: the declared port weight
when the target port is distinct and reciprocates with opposite weight, and `0` otherwise. -/
@[expose] def activeWeight {Q R Sol : Type*} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    [Fintype R] (red : BlackBoxPPA3Reduction Q R Sol Problem d) (oracle : Q → R)
    (u : Fin red.numVerts) (j : Fin 3) : ZMod 3 :=
  let tgt := (red.portTarget u j).eval oracle
  let c := (red.portWeight u j).eval oracle
  if tgt ≠ (u, j) ∧ (red.portTarget tgt.1 tgt.2).eval oracle = (u, j) ∧
      (red.portWeight tgt.1 tgt.2).eval oracle = -c then c else 0

/-- Active oriented port weights pair up with opposite signs, so their total sum in `ZMod 3` is
always `0`. -/
theorem sum_activeWeight_eq_zero {Q R Sol : Type*} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    [Fintype R] (red : BlackBoxPPA3Reduction Q R Sol Problem d) (oracle : Q → R) :
    ∑ u : Fin red.numVerts, ∑ j : Fin 3, red.activeWeight oracle u j = 0 := by
  let tgt (p : Fin red.numVerts × Fin 3) := (red.portTarget p.1 p.2).eval oracle
  let wt (p : Fin red.numVerts × Fin 3) := (red.portWeight p.1 p.2).eval oracle
  let act (p : Fin red.numVerts × Fin 3) : Prop :=
    tgt p ≠ p ∧ tgt (tgt p) = p ∧ wt (tgt p) = -wt p
  let inv (p : Fin red.numVerts × Fin 3) := if act p then tgt p else p
  have hact_tgt : ∀ {p}, act p → act (tgt p) := fun {p} ⟨hne, hback, hwt⟩ =>
    ⟨hback.symm ▸ hne.symm, by rw [hback], by rw [hback, hwt, neg_neg]⟩
  have hinv_invol : Function.Involutive inv := fun p => by
    dsimp only [inv]
    split_ifs with hp htp
    · exact hp.2.1
    · exact absurd (hact_tgt hp) htp
    · rfl
  have hw_inv : ∀ p, red.activeWeight oracle (inv p).1 (inv p).2 =
      -red.activeWeight oracle p.1 p.2 := fun p => by
    dsimp only [inv, activeWeight]
    change (if act (if act p then tgt p else p) then wt (if act p then tgt p else p) else 0) =
      -(if act p then wt p else 0)
    split_ifs with hp htp
    · exact hp.2.2
    · exact absurd (hact_tgt hp) htp
    · simp
  have hsum_neg : (∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle p.1 p.2) =
      -(∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle p.1 p.2) := by
    calc ∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle p.1 p.2
        = ∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle (inv p).1 (inv p).2 :=
          (Equiv.sum_comp hinv_invol.toPerm fun p => red.activeWeight oracle p.1 p.2).symm
      _ = ∑ p : Fin red.numVerts × Fin 3, -red.activeWeight oracle p.1 p.2 :=
          Finset.sum_congr rfl fun p _ => hw_inv p
      _ = -(∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle p.1 p.2) := by
          rw [Finset.sum_neg_distrib]
  rw [← Fintype.sum_prod_type']
  have h3 : (3 : ZMod 3) = 0 := rfl
  linear_combination
    (∑ p : Fin red.numVerts × Fin 3, red.activeWeight oracle p.1 p.2) * h3 - hsum_neg

/-- **Totality of `BlackBoxPPA3Reduction`**: for every oracle, the net `ZMod 3` divergence sums to
`0 ≠ 1`, so some vertex has unexpected divergence and decodes to a valid solution of `Problem`. -/
theorem exists_solution {Q R Sol : Type*} {Problem : (Q → R) → Sol → Prop} {d : ℕ} [Fintype R]
    (red : BlackBoxPPA3Reduction Q R Sol Problem d) (oracle : Q → R) :
    ∃ v : Fin red.numVerts, Problem oracle ((red.decode v).eval oracle) := by
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  have hne : ∃ v : Fin red.numVerts,
      (∑ j : Fin 3, red.activeWeight oracle v j) ≠ (if v = v₀ then 1 else 0) := by
    by_contra hall
    push Not at hall
    have h01 : (0 : ZMod 3) = 1 := by
      calc (0 : ZMod 3)
          = ∑ u : Fin red.numVerts, ∑ j : Fin 3, red.activeWeight oracle u j :=
            (red.sum_activeWeight_eq_zero oracle).symm
        _ = ∑ u : Fin red.numVerts, (if u = v₀ then (1 : ZMod 3) else 0) :=
            Finset.sum_congr rfl fun u _ => hall u
        _ = 1 := by simp
    exact zero_ne_one h01
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, red.sound oracle v hv⟩

end BlackBoxPPA3Reduction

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

/-! ### Shared polynomial-indicator and list-factorization infrastructure -/

section IndicatorInfrastructure

variable {Q R V K : Type*} [Fintype R] [CommRing K]

private theorem sym2_other_other {α : Type*} {e : Sym2 α} (hnd : ¬ e.IsDiag) {u : α}
    (hu : u ∈ e) (hoth : hu.other ∈ e) : hoth.other = u := by
  have hne : hu.other ≠ u := fun h => hnd ((h ▸ Sym2.other_spec hu) ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hpair : s(hu.other, hoth.other) = s(hu.other, u) :=
    (Sym2.other_spec hoth).trans ((Sym2.other_spec hu).symm.trans Sym2.eq_swap)
  exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2) (fun h => absurd h.1 hne)

private theorem totalDegree_list_prod_le {α : Type*} (f : α → MvPolynomial V K)
    (hf : ∀ a, (f a).totalDegree ≤ 1) (L : List α) :
    (L.map f).prod.totalDegree ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hm := MvPolynomial.totalDegree_mul (f a) (L.map f).prod
    have hfa := hf a
    omega

private theorem exists_mul_eq_prod_of_nodup_subset {α : Type*} (f : α → MvPolynomial V K)
    (hf : ∀ a, (f a).totalDegree ≤ 1) :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ a ∈ L₁, a ∈ L₂) →
      ∃ q : MvPolynomial V K, q.totalDegree + L₁.length ≤ L₂.length ∧
        (L₂.map f).prod = (L₁.map f).prod * q := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _
    exact ⟨(L₂.map f).prod, by simpa using totalDegree_list_prod_le f hf L₂, by simp⟩
  | cons a L₁ ih =>
    intro L₂ hnd hsub
    rw [List.nodup_cons] at hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub a (List.mem_cons_self ..))
    have hsub' : ∀ b ∈ L₁, b ∈ pre ++ post := fun b hb => by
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

/-- Degree-`≤ 1` branch-factor encoding of a query alphabet `(Q, R)` into `MvPolynomial V K`. -/
private structure QueryBranchEncoding (Q R V K : Type*) [Fintype R] [CommRing K] where
  factor : Q → R → MvPolynomial V K
  totalDegree_factor_le : ∀ q r, (factor q r).totalDegree ≤ 1

/-- Indicator polynomial of output `y` for a query decision tree under branch encoding `enc`. -/
private noncomputable def indicatorPoly {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) : QueryDecisionTree Q R γ → γ → MvPolynomial V K
  | .leaf out, y => if out = y then 1 else 0
  | .branch q next, y => ∑ r : R, enc.factor q r * indicatorPoly enc (next r) y

private theorem indicatorPoly_bind {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁] [DecidableEq γ₂]
    (enc : QueryBranchEncoding Q R V K) (t : QueryDecisionTree Q R γ₁)
    (k : γ₁ → QueryDecisionTree Q R γ₂) (c : γ₂) :
    indicatorPoly enc (t.bind k) c =
      ∑ a : γ₁, indicatorPoly enc t a * indicatorPoly enc (k a) c := by
  induction t with
  | leaf out =>
    simp only [QueryDecisionTree.bind, indicatorPoly, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | branch q next ih =>
    simp only [QueryDecisionTree.bind, indicatorPoly, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by ring

private theorem indicatorPoly_map_decide {γ : Type*} [Finite γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : QueryDecisionTree Q R γ) (x : γ) :
    indicatorPoly enc (t.map fun y => decide (y = x)) true = indicatorPoly enc t x := by
  let _ := Fintype.ofFinite γ
  rw [QueryDecisionTree.map_eq_bind, indicatorPoly_bind]
  simp only [indicatorPoly, decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem indicatorPoly_map_pair_left {γ₁ γ₂ : Type*} [DecidableEq γ₁] [DecidableEq γ₂]
    (enc : QueryBranchEncoding Q R V K) (t : QueryDecisionTree Q R γ₂) (b b' : γ₁) (y : γ₂) :
    indicatorPoly enc (t.map fun c => (b, c)) (b', y) =
      (if b = b' then 1 else 0) * indicatorPoly enc t y := by
  induction t with
  | leaf out =>
    by_cases hb : b = b' <;> by_cases ho : out = y <;> simp [QueryDecisionTree.map, indicatorPoly,
      hb, ho]
  | branch q next ih =>
    simp only [QueryDecisionTree.map, indicatorPoly, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

private theorem totalDegree_indicatorPoly_le {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : QueryDecisionTree Q R γ) (y : γ) :
    (indicatorPoly enc t y).totalDegree ≤ t.depth := by
  induction t with
  | leaf out =>
    simp only [indicatorPoly, QueryDecisionTree.depth_leaf]
    split_ifs <;> simp
  | branch q next ih =>
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    have hm := MvPolynomial.totalDegree_mul (enc.factor q r) (indicatorPoly enc (next r) y)
    have hf := enc.totalDegree_factor_le q r
    have hih := ih r
    have hlt := QueryDecisionTree.depth_next_lt q next r
    omega

private theorem one_sub_sum_indicatorPoly_ns {γ : Type*} [Fintype γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) {F : List (MvPolynomial V K)}
    (hstep : ∀ q, ∃ P, NS.IsProof F P (1 - ∑ r : R, enc.factor q r) ∧ NS.degree F P ≤ 1)
    (t : QueryDecisionTree Q R γ) :
    ∃ P, NS.IsProof F P (1 - ∑ y : γ, indicatorPoly enc t y) ∧ NS.degree F P ≤ t.depth := by
  induction t with
  | leaf out =>
    refine ⟨fun _ => 0, ?_, by simp [NS.degree_zero]⟩
    simpa [indicatorPoly] using NS.IsProof.zero F
  | branch q next ih =>
    have hsum_eq : 1 - ∑ y : γ, indicatorPoly enc (.branch q next) y =
        (1 - ∑ r : R, enc.factor q r) +
          ∑ r : R, enc.factor q r * (1 - ∑ y : γ, indicatorPoly enc (next r) y) := by
      simp only [indicatorPoly]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    obtain ⟨P₁, hP₁, hd₁⟩ := hstep q
    choose P₂ hP₂ hd₂ using ih
    refine ⟨fun i => P₁ i + ∑ r : R, enc.factor q r * P₂ r i, ?_, ?_⟩
    · rw [hsum_eq]
      exact hP₁.add (NS.IsProof.sum Finset.univ fun r _ => (hP₂ r).mul_left (enc.factor q r))
    · refine (NS.degree_add_le F _ _).trans (max_le (hd₁.trans (by simp [QueryDecisionTree.depth]))
        (NS.degree_sum_le F Finset.univ (fun r i => enc.factor q r * P₂ r i) fun r _ => ?_))
      have hm := NS.degree_mul_left_le F (enc.factor q r) (P₂ r)
      have hf := enc.totalDegree_factor_le q r
      have hlt := QueryDecisionTree.depth_next_lt q next r
      have h2 := hd₂ r
      omega

private theorem sum_indicatorPoly_eq_one {γ : Type*} [Fintype γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (hsum : ∀ q, ∑ r : R, enc.factor q r = 1)
    (t : QueryDecisionTree Q R γ) :
    ∑ y : γ, indicatorPoly enc t y = 1 := by
  induction t with
  | leaf out => simp [indicatorPoly]
  | branch q next ih =>
    simp only [indicatorPoly]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, hsum]

private theorem indicatorPoly_eq_zero_of_notMem_leaves {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : QueryDecisionTree Q R γ) (c : γ)
    (hc : c ∉ t.leaves) : indicatorPoly enc t c = 0 := by
  induction t with
  | leaf out =>
    have hne : out ≠ c := fun h => hc (by simp [QueryDecisionTree.leaves, h])
    simp [indicatorPoly, hne]
  | branch q next ih =>
    exact Finset.sum_eq_zero fun r _ => by
      rw [ih r fun h => hc (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩), mul_zero]

private theorem sum_leaves_indicatorPoly_eq_one {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (hsum : ∀ q, ∑ r : R, enc.factor q r = 1)
    (t : QueryDecisionTree Q R γ) :
    ∑ c ∈ t.leaves, indicatorPoly enc t c = 1 := by
  induction t with
  | leaf out => simp [QueryDecisionTree.leaves, indicatorPoly]
  | branch q next ih =>
    have hsub : ∀ r : R, ∑ c ∈ (QueryDecisionTree.branch q next).leaves,
        indicatorPoly enc (next r) c = 1 := fun r => by
      rw [← ih r, QueryDecisionTree.leaves_branch]
      symm
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r' => (next r').leaves)
        (Finset.mem_univ r)) fun c _ hc =>
        indicatorPoly_eq_zero_of_notMem_leaves enc (next r) c hc
    simp only [indicatorPoly]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsub, mul_one, hsum]

private theorem exists_ns_prod_mul_indicatorPoly {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) {F : List (MvPolynomial V K)}
    {Bad : (Q → R) → Prop} {y : γ} {B : ℕ}
    (hleaf : ∀ S : List (Q × R), S.length ≤ B →
      (∀ f : Q → R, (∀ p ∈ S, f p.1 = p.2) → Bad f) →
      ∃ P, NS.IsProof F P ((S.map fun p => enc.factor p.1 p.2).prod) ∧
        NS.degree F P ≤ S.length) :
    ∀ (t : QueryDecisionTree Q R γ) (S : List (Q × R)),
      S.length + t.depth ≤ B →
      (∀ f : Q → R, (∀ p ∈ S, f p.1 = p.2) → t.eval f = y → Bad f) →
      ∃ P, NS.IsProof F P ((S.map fun p => enc.factor p.1 p.2).prod * indicatorPoly enc t y) ∧
        NS.degree F P ≤ S.length + t.depth := by
  intro t
  induction t with
  | leaf out =>
    intro S hlen hsound
    by_cases hout : out = y
    · subst hout
      simp only [indicatorPoly, ↓reduceIte, mul_one, QueryDecisionTree.depth_leaf,
        add_zero] at hlen ⊢
      exact hleaf S hlen fun f hf => hsound f hf rfl
    · exact ⟨fun _ => 0, by simpa [indicatorPoly, hout] using NS.IsProof.zero F,
        by simp [NS.degree_zero]⟩
  | branch q next ih =>
    intro S hlen hsound
    have hbr : ∀ r : R, ∃ P, NS.IsProof F P
        ((S.map fun p => enc.factor p.1 p.2).prod *
          (enc.factor q r * indicatorPoly enc (next r) y)) ∧
        NS.degree F P ≤ S.length + (QueryDecisionTree.branch q next).depth := fun r => by
      have hlt := QueryDecisionTree.depth_next_lt q next r
      obtain ⟨P, hP, hPd⟩ := ih r ((q, r) :: S) (by simp only [List.length_cons]; omega)
        fun f hf hev => hsound f (fun p hp => hf p (List.mem_cons_of_mem _ hp))
          (by simpa [QueryDecisionTree.eval_branch, hf (q, r) (List.mem_cons_self ..)] using hev)
      refine ⟨P, ?_, hPd.trans (by simp only [List.length_cons]; omega)⟩
      simpa only [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm] using hP
    choose P hP hPd using hbr
    refine ⟨fun i => ∑ r : R, P r i, ?_, NS.degree_sum_le F Finset.univ P fun r _ => hPd r⟩
    simpa only [indicatorPoly, Finset.mul_sum] using NS.IsProof.sum Finset.univ fun r _ => hP r

end IndicatorInfrastructure

/-! ### Generic `PPAD^{dt}` flow telescoping into Nullstellensatz -/

section PPADFlow

variable {Q R V K : Type*} [Fintype R] [CommRing K]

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
    QueryDecisionTree Q R ((Bool × Bool) × Sol) :=
  (ppadHasInTree red v).bind fun bi =>
    (ppadHasOutTree red v).bind fun bo => (red.decode v).map fun s => ((bi, bo), s)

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
  have hs := red.succ_depth v
  have hb := QueryDecisionTree.depth_bind_le (red.succ v)
    (fun w => if w = v ∨ w = ⟨0, red.numVerts_pos⟩ then .leaf false
      else (red.pred w).map fun u => decide (u = v))
    (d₂ := d) fun w => by split_ifs <;> simp [red.pred_depth]
  dsimp only [ppadHasOutTree]
  omega

private theorem depth_ppadJointTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (ppadJointTree red v).depth ≤ 5 * d := by
  have h1 := depth_ppadHasInTree_le red v
  have h2 := depth_ppadHasOutTree_le red v
  have h4 := QueryDecisionTree.depth_bind_le (ppadHasInTree red v)
    (fun bi => (ppadHasOutTree red v).bind fun bo => (red.decode v).map fun s => ((bi, bo), s))
    (d₂ := 3 * d) fun bi =>
      (QueryDecisionTree.depth_bind_le (ppadHasOutTree red v)
        (fun bo => (red.decode v).map fun s => ((bi, bo), s))
        (d₂ := d) fun _ => by simp [red.decode_depth]).trans (by omega)
  dsimp only [ppadJointTree]
  omega

private theorem ppadJointTree_sound {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) (bi bo : Bool)
    (a : Sol)
    (hcond : (v = ⟨0, red.numVerts_pos⟩ ∧ bi = false ∧ bo = false) ∨
      (v ≠ ⟨0, red.numVerts_pos⟩ ∧ bi ≠ bo))
    (f : Q → R) (hev : (ppadJointTree red v).eval f = ((bi, bo), a)) : Problem f a := by
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  simp only [ppadJointTree, QueryDecisionTree.eval_bind, QueryDecisionTree.eval_map,
    Prod.mk.injEq] at hev
  obtain ⟨⟨hbi, hbo⟩, ha_eq⟩ := hev
  rw [← ha_eq]
  refine red.sound f v ?_
  have hin_iff : (ppadHasInTree red v).eval f = true ↔
      v ≠ v₀ ∧ (red.pred v).eval f ≠ v ∧ (red.succ ((red.pred v).eval f)).eval f = v := by
    dsimp only [ppadHasInTree]
    split_ifs with hv
    · simp [v₀, hv]
    · simp only [v₀, hv, QueryDecisionTree.eval_bind, ne_eq, not_false_eq_true, true_and]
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
  · exact Or.inl ⟨hv, fun hout => Bool.false_ne_true (hbo ▸ hout_iff.mpr hout)⟩
  · refine Or.inr ⟨hv, fun heq => hne ?_⟩
    rw [← hbi, ← hbo]
    cases h1 : (ppadHasInTree red v).eval f <;> cases h2 : (ppadHasOutTree red v).eval f
    · rfl
    · exact absurd (hin_iff.mpr (heq.mpr (hout_iff.mp h2))) (by simp [h1])
    · exact absurd (hout_iff.mpr (heq.mp (hin_iff.mp h1))) (by simp [h2])
    · rfl

/-- Flow-telescoping reduction: if every end-of-line solution leaf `((bi, bo), a)` of the
depth-`≤ 5d` joint tree `ppadJointTree red v` has a degree-`≤ 5d` NS proof from `F`, then `F` has a
degree-`≤ 5d` NS refutation. -/
private theorem ppad_ns_refutation_of_joint_leaves {Sol : Type} [Finite Sol] [DecidableEq Sol]
    {Problem : (Q → R) → Sol → Prop} {d : ℕ} {F : List (MvPolynomial V K)}
    (enc : QueryBranchEncoding Q R V K)
    (hstep : ∀ q, ∃ P, NS.IsProof F P (1 - ∑ r : R, enc.factor q r) ∧ NS.degree F P ≤ 1)
    (red : BlackBoxPPADReduction Q R Sol Problem d)
    (hleaf : ∀ (v : Fin red.numVerts) (bi bo : Bool) (a : Sol),
      ((v = ⟨0, red.numVerts_pos⟩ ∧ bi = false ∧ bo = false) ∨
        (v ≠ ⟨0, red.numVerts_pos⟩ ∧ bi ≠ bo)) →
      ∃ P, NS.IsProof F P (indicatorPoly enc (ppadJointTree red v) ((bi, bo), a)) ∧
        NS.degree F P ≤ 5 * d) :
    NS.RefutableInDegree F (5 * d) := by
  classical
  let _ := Fintype.ofFinite Sol
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  let E' (a b : Fin red.numVerts) : MvPolynomial V K :=
    if a ≠ b ∧ b ≠ v₀ then
      indicatorPoly enc (red.succ a) b * indicatorPoly enc (red.pred b) a
    else 0
  let defect (v : Fin red.numVerts) : MvPolynomial V K :=
    (if v = v₀ then 1 else 0) + ∑ u : Fin red.numVerts, E' u v - ∑ w : Fin red.numVerts, E' v w
  have hsum_defect : ∑ v : Fin red.numVerts, defect v = 1 := by
    simp only [defect, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun v u => E' u v), add_sub_cancel_right]
  have hdef_ns : ∀ v : Fin red.numVerts,
      ∃ P, NS.IsProof F P (defect v) ∧ NS.degree F P ≤ 5 * d := by
    intro v
    let inT := ppadHasInTree red v
    let outT := ppadHasOutTree red v
    have hind_out : indicatorPoly enc outT true = ∑ w : Fin red.numVerts, E' v w := by
      dsimp only [outT, ppadHasOutTree]
      rw [indicatorPoly_bind]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [E', v₀]
      by_cases hw : w = v ∨ w = ⟨0, red.numVerts_pos⟩
      · rw [ite_eq_left hw, ite_eq_right (show ¬ (v ≠ w ∧ w ≠ ⟨0, red.numVerts_pos⟩) by tauto)]
        simp [indicatorPoly]
      · rw [ite_eq_right hw, ite_eq_left (show v ≠ w ∧ w ≠ ⟨0, red.numVerts_pos⟩ by tauto),
          indicatorPoly_map_decide]
    have hind_in : indicatorPoly enc inT true = ∑ u : Fin red.numVerts, E' u v := by
      dsimp only [inT, ppadHasInTree]
      by_cases hv : v = v₀
      · simp [E', hv, v₀, indicatorPoly]
      · rw [ite_eq_right hv, indicatorPoly_bind]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u = v <;> simp [E', hu, hv, indicatorPoly, indicatorPoly_map_decide, mul_comm]
    have hjoint (bi bo : Bool) (a : Sol) :
        indicatorPoly enc (ppadJointTree red v) ((bi, bo), a) =
          indicatorPoly enc inT bi * indicatorPoly enc outT bo *
            indicatorPoly enc (red.decode v) a := by
      simp only [ppadJointTree, inT, outT, indicatorPoly_bind, indicatorPoly_map_pair_left,
        Prod.mk.injEq, Fintype.sum_bool]
      cases bi <;> cases bo <;> simp [mul_assoc]
    obtain ⟨Ps, hPs, hPsd⟩ := one_sub_sum_indicatorPoly_ns enc hstep (red.decode v)
    obtain ⟨Pi, hPi, hPid⟩ := one_sub_sum_indicatorPoly_ns enc hstep inT
    obtain ⟨Po, hPo, hPod⟩ := one_sub_sum_indicatorPoly_ns enc hstep outT
    have hdin : inT.depth ≤ 2 * d := depth_ppadHasInTree_le red v
    have hdout : outT.depth ≤ 2 * d := depth_ppadHasOutTree_le red v
    have hpair (bi bo : Bool)
        (hc : (v = v₀ ∧ bi = false ∧ bo = false) ∨ (v ≠ v₀ ∧ bi ≠ bo)) :
        ∃ P, NS.IsProof F P (indicatorPoly enc inT bi * indicatorPoly enc outT bo) ∧
          NS.degree F P ≤ 5 * d := by
      choose Pl hPl hPld using fun a : Sol => hleaf v bi bo a hc
      let c := indicatorPoly enc inT bi * indicatorPoly enc outT bo
      have hcdeg : c.totalDegree ≤ 4 * d := (MvPolynomial.totalDegree_mul _ _).trans <|
        (Nat.add_le_add ((totalDegree_indicatorPoly_le enc inT bi).trans hdin)
          ((totalDegree_indicatorPoly_le enc outT bo).trans hdout)).trans (by omega)
      refine ⟨fun i => c * Ps i + ∑ a : Sol, Pl a i, ?_, (NS.degree_add_le F _ _).trans (max_le
        ((NS.degree_mul_left_le F c Ps).trans
          ((Nat.add_le_add (hPsd.trans (red.decode_depth v)) hcdeg).trans (by omega)))
        (NS.degree_sum_le F Finset.univ Pl fun a _ => hPld a))⟩
      have hid : c = c * (1 - ∑ a : Sol, indicatorPoly enc (red.decode v) a) +
          ∑ a : Sol, indicatorPoly enc (ppadJointTree red v) ((bi, bo), a) := by
        simp_rw [hjoint, ← Finset.mul_sum]
        ring
      exact (Eq.ndrec (motive := fun q => NS.IsProof F _ q)
        ((hPs.mul_left c).add (NS.IsProof.sum Finset.univ fun a _ => hPl a)) hid.symm)
    by_cases hv : v = v₀
    · obtain ⟨P₂, hP₂, hP₂d⟩ := hpair false false (Or.inl ⟨hv, rfl, rfl⟩)
      have hin0 : indicatorPoly enc inT false = 1 := by
        simp [inT, ppadHasInTree, hv, v₀, indicatorPoly]
      have hdef : defect v = (1 - ∑ b : Bool, indicatorPoly enc outT b) +
          indicatorPoly enc inT false * indicatorPoly enc outT false := by
        simp only [defect, hv, ↓reduceIte, hind_out, E', ne_eq, not_true_eq_false, and_false,
          Finset.sum_const_zero, add_zero, Fintype.sum_bool, hin0, one_mul]
        ring
      exact ⟨fun i => Po i + P₂ i, hdef ▸ hPo.add hP₂,
        (NS.degree_add_le F _ _).trans (max_le (hPod.trans (by omega)) hP₂d)⟩
    · obtain ⟨Ptf, hPtf, hPtfd⟩ := hpair true false (Or.inr ⟨hv, by decide⟩)
      obtain ⟨Pft, hPft, hPftd⟩ := hpair false true (Or.inr ⟨hv, by decide⟩)
      let it := indicatorPoly enc inT true
      let ot := indicatorPoly enc outT true
      have hdef : defect v = it * (1 - ∑ b : Bool, indicatorPoly enc outT b) +
          (-ot) * (1 - ∑ b : Bool, indicatorPoly enc inT b) +
          (it * indicatorPoly enc outT false + (-1) * (indicatorPoly enc inT false * ot)) := by
        simp only [defect, hv, ↓reduceIte, zero_add, hind_in, hind_out, Fintype.sum_bool, it, ot]
        ring
      have dit : it.totalDegree ≤ 2 * d := (totalDegree_indicatorPoly_le enc inT true).trans hdin
      have dot : (-ot).totalDegree ≤ 2 * d := (MvPolynomial.totalDegree_neg ot).le.trans
        ((totalDegree_indicatorPoly_le enc outT true).trans hdout)
      refine ⟨fun i => (it * Po i + (-ot) * Pi i) + (Ptf i + (-1) * Pft i),
        hdef ▸ ((hPo.mul_left it).add (hPi.mul_left (-ot))).add (hPtf.add (hPft.mul_left (-1))),
        (NS.degree_add_le F _ _).trans (max_le ((NS.degree_add_le F _ _).trans (max_le
          ((NS.degree_mul_left_le F it Po).trans (by omega))
          ((NS.degree_mul_left_le F (-ot) Pi).trans (by omega))))
          ((NS.degree_add_le F _ _).trans (max_le hPtfd
            ((NS.degree_mul_left_le F (-1) Pft).trans (by simp; omega)))))⟩
  choose P hP hPd using hdef_ns
  exact ⟨fun i => ∑ v : Fin red.numVerts, P v i,
    hsum_defect ▸ NS.IsProof.sum Finset.univ fun v _ => hP v,
    NS.degree_sum_le F Finset.univ P fun v _ => hPd v⟩

end PPADFlow

/-! ### 1. `PPA^{dt} ⊄ PPAD^{dt}` via `Lonely_{2m+1}` and `NS(ℚ)` -/

section LonelySeparation

variable {m : ℕ} {R : Type*} [CommRing R]

private noncomputable def lonelyBranchEncoding (m : ℕ) (R : Type*) [CommRing R] :
    QueryBranchEncoding (Fin (2 * m + 1)) (Fin (2 * m + 1)) (LonelyVar m) R where
  factor u r := if h : u = r then 0 else X (lonelyEdge u r h)
  totalDegree_factor_le u r := by
    split_ifs
    · simp
    · exact MvPolynomial.totalDegree_X_le _

private theorem one_sub_sum_lonelyBranchEncoding (u : Fin (2 * m + 1)) :
    1 - ∑ r : Fin (2 * m + 1), (lonelyBranchEncoding m R).factor u r = lonelyVertexPoly u := by
  classical
  rw [lonelyVertexPoly]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  simp only [lonelyBranchEncoding, ↓reduceDIte, add_zero]
  refine Finset.sum_bij (fun r hr => lonelyEdge u r (Finset.mem_erase.mp hr).1.symm)
    (fun r hr => lonelyEdge_mem_incidentEdges (Finset.mem_erase.mp hr).1.symm)
    (fun r₁ h₁ r₂ h₂ heq => ?_) (fun e he => ?_) (fun r hr => ?_)
  · have hpair : s(u, r₁) = s(u, r₂) := congrArg Subtype.val heq
    exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2)
      (fun h => absurd h.1 (Finset.mem_erase.mp h₂).1.symm)
  · have hu : u ∈ e.val := mem_incidentEdges.mp he
    have hne : hu.other ≠ u := fun h =>
      e.property ((h ▸ Sym2.other_spec hu) ▸ Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨hu.other, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Subtype.ext (Sym2.other_spec hu)⟩
  · simp [(Finset.mem_erase.mp hr).1.symm]

/-- Convert a matching `M` on $K_{2m+1}$ into a total involution partner oracle. -/
private noncomputable def matchingInvolution (M : Finset (LonelyVar m)) :
    Fin (2 * m + 1) → Fin (2 * m + 1) :=
  open Classical in
  fun u => if h : ∃ e ∈ M, u ∈ e.val then (h.choose_spec.2).other else u

private theorem matchingInvolution_edge {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {e : LonelyVar m} (he : e ∈ M) {u : Fin (2 * m + 1)} (hu : u ∈ e.val) :
    matchingInvolution M u = hu.other := by
  classical
  have hex : ∃ e' ∈ M, u ∈ e'.val := ⟨e, he, hu⟩
  simp only [matchingInvolution, hex, ↓reduceDIte]
  have heq : hex.choose = e := hM hex.choose hex.choose_spec.1 e he u hex.choose_spec.2 hu
  have hs1 : s(u, (hex.choose_spec.2).other) = e.val := heq ▸ Sym2.other_spec hex.choose_spec.2
  have hpair : s(u, (hex.choose_spec.2).other) = s(u, hu.other) :=
    hs1.trans (Sym2.other_spec hu).symm
  have hne : hu.other ≠ u := fun h =>
    e.property ((h ▸ Sym2.other_spec hu) ▸ Sym2.mk_isDiag_iff.mpr rfl)
  exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2) (fun h => absurd h.1.symm hne)

private theorem matchingInvolution_not_lonely {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {a : Fin (2 * m + 1)} (ha : a ∈ coveredVerts M) :
    ¬ lonelyQueryProblem m (matchingInvolution M) a := by
  obtain ⟨e, he, hae⟩ := mem_coveredVerts.mp ha
  have hoth_mem : hae.other ∈ e.val := by
    have h : hae.other ∈ s(a, hae.other) := Sym2.mem_mk_right _ _
    rwa [Sym2.other_spec hae] at h
  have hne : hae.other ≠ a := fun h =>
    e.property ((h ▸ Sym2.other_spec hae) ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hfa : matchingInvolution M a = hae.other := matchingInvolution_edge hM he hae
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
  · have hfree : ((Finset.univ \ coveredVerts M).erase a).card = 2 * (m - M.card) := by
      finset_card [card_coveredVerts_of_isMatching hM]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ \ coveredVerts M).erase a).card by
      omega)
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
    exact ⟨insert e M, he_match, Finset.subset_insert _ _,
      mem_coveredVerts.mpr ⟨e, Finset.mem_insert_self _ _, Sym2.mem_mk_left a b⟩⟩

private theorem lonely_leaf_ns (hm : 0 < m) (a : Fin (2 * m + 1))
    (S : List (Fin (2 * m + 1) × Fin (2 * m + 1))) (hlen : S.length ≤ m - 1)
    (hsound : ∀ f, (∀ p ∈ S, f p.1 = p.2) → lonelyQueryProblem m f a) :
    ∃ P, NS.IsProof (lonelyPolys m R) P
        ((S.map fun p => (lonelyBranchEncoding m R).factor p.1 p.2).prod) ∧
      NS.degree (lonelyPolys m R) P ≤ S.length := by
  classical
  let enc := lonelyBranchEncoding m R
  by_cases hdiag : ∃ p ∈ S, p.1 = p.2
  · obtain ⟨p, hp, hpeq⟩ := hdiag
    have hzero : (S.map fun q => enc.factor q.1 q.2).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by simp [enc, lonelyBranchEncoding, hpeq]⟩)
    refine ⟨fun _ => 0, ?_, by simp [NS.degree_zero]⟩
    rw [hzero]
    exact NS.IsProof.zero _
  · push Not at hdiag
    let toEdge (p : {q // q ∈ S}) : LonelyVar m :=
      lonelyEdge p.val.1 p.val.2 (hdiag p.val p.property)
    let M : Finset (LonelyVar m) := S.attach.toFinset.image toEdge
    by_cases hM : IsMatching M
    · exfalso
      have hcard : M.card < m := by
        have h1 : M.card ≤ S.attach.toFinset.card := Finset.card_image_le
        have h2 : S.attach.toFinset.card ≤ S.attach.length := List.toFinset_card_le _
        rw [List.length_attach] at h2
        omega
      obtain ⟨M', hM', hsub, ha'⟩ := exists_matching_extend_cover hM hcard a
      refine matchingInvolution_not_lonely hM' ha' (hsound (matchingInvolution M') fun p hp => ?_)
      have heM' : toEdge ⟨p, hp⟩ ∈ M' :=
        hsub (Finset.mem_image.mpr ⟨⟨p, hp⟩, List.mem_toFinset.mpr (List.mem_attach S _), rfl⟩)
      have hmem : p.1 ∈ (toEdge ⟨p, hp⟩).val := Sym2.mem_mk_left p.1 p.2
      rw [matchingInvolution_edge hM' heM' hmem]
      exact (Sym2.eq_iff.mp (Sym2.other_spec hmem)).elim (fun h => h.2)
        (fun h => absurd h.1 (hdiag p hp))
    · unfold IsMatching at hM
      push Not at hM
      obtain ⟨e₁, he₁, e₂, he₂, u, hu₁, hu₂, hne⟩ := hM
      obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
      have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
      have hsub : ∀ p ∈ [p₁, p₂], p ∈ S := fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
      obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
        (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => enc.factor p.1 p.2)
        (fun p => enc.totalDegree_factor_le p.1 p.2) [p₁, p₂] S (by simp [hpne]) hsub
      have hprod : ([p₁, p₂].map fun p => enc.factor p.1 p.2).prod =
          X (toEdge ⟨p₁, hp₁⟩) * X (toEdge ⟨p₂, hp₂⟩) := by
        simp [enc, lonelyBranchEncoding, toEdge, hdiag p₁ hp₁, hdiag p₂ hp₂]
      obtain ⟨idx, hidx⟩ := List.get_of_mem
        (lonelyConflict_mem_lonelyPolys (R := R) hne hu₁ hu₂)
      refine ⟨Pi.single idx q, ?_, (NS.degree_single_le _ idx q).trans ?_⟩
      · rw [hqeq, hprod]
        exact hidx ▸ NS.IsProof.single_mul (lonelyPolys m R) idx q
      · rw [hidx]
        have hd1 : (X (toEdge ⟨p₁, hp₁⟩) * X (toEdge ⟨p₂, hp₂⟩) :
            MvPolynomial (LonelyVar m) R).totalDegree ≤ 2 := by total_degree
        simp only [List.length_cons, List.length_nil] at hqdeg
        omega

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Lonely_{2m+1}`** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, §5]: over every commutative ring `R`, any black-box `PPAD` reduction
of depth `d` solving `lonelyQueryProblem m` induces a Nullstellensatz refutation of
`lonelyPolys m R` of degree at most `5 * d + 1`. -/
theorem ns_refutableInDegree_lonelyPolys_of_ppad {m d : ℕ} (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) d) :
    NS.RefutableInDegree (lonelyPolys m R) (5 * d + 1) := by
  by_cases hsmall : 5 * d < m
  · have hstep : ∀ u : Fin (2 * m + 1), ∃ P, NS.IsProof (lonelyPolys m R) P
        (1 - ∑ r : Fin (2 * m + 1), (lonelyBranchEncoding m R).factor u r) ∧
        NS.degree (lonelyPolys m R) P ≤ 1 := fun u => by
      obtain ⟨idx, hidx⟩ := List.get_of_mem (lonelyVertexPoly_mem_lonelyPolys (m := m) (R := R) u)
      refine ⟨Pi.single idx 1, ?_, (NS.degree_single_le _ idx 1).trans ?_⟩
      · rw [one_sub_sum_lonelyBranchEncoding]
        exact hidx ▸ NS.IsProof.single (lonelyPolys m R) idx
      · rw [hidx, MvPolynomial.totalDegree_one, add_zero]
        exact totalDegree_lonelyVertexPoly_le u
    have h5d : NS.RefutableInDegree (lonelyPolys m R) (5 * d) := by
      refine ppad_ns_refutation_of_joint_leaves (lonelyBranchEncoding m R) hstep red
        fun v bi bo a hcond => ?_
      have hdepth := depth_ppadJointTree_le red v
      obtain ⟨P, hP, hPd⟩ := exists_ns_prod_mul_indicatorPoly (lonelyBranchEncoding m R)
        (lonely_leaf_ns (by omega) a) (ppadJointTree red v) [] (by simp; omega)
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

/-- **Depth-`1` black-box `PPA` upper bound for `Lonely_{2m+1}`**: `lonelyQueryProblem m` admits a
depth-`1` black-box `PPA` reduction on `2 * (2 * m + 1)` vertices, witnessing `PPA^{dt} ⊄ PPAD^{dt}`
together with `lonely_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPAReduction_lonely (m : ℕ) :
    ∃ red : BlackBoxPPAReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) 1, red.numVerts = 2 * (2 * m + 1) := by
  let flipPair (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
    if hu0 : u.val = 0 then u
    else if hodd : u.val % 2 = 1 then ⟨u.val + 1, by omega⟩ else ⟨u.val - 1, by omega⟩
  have hflip_invol : ∀ u, flipPair (flipPair u) = u := fun u => by
    by_cases h0 : u.val = 0
    · simp only [flipPair, h0, ↓reduceDIte]
    · by_cases h1 : u.val % 2 = 1
      · have ha : flipPair u = ⟨u.val + 1, by omega⟩ := by
          simp only [flipPair, h0, h1, ↓reduceDIte]
        ext
        rw [ha]
        simp only [flipPair, show ¬ u.val + 1 = 0 by omega,
          show ¬ (u.val + 1) % 2 = 1 by omega, ↓reduceDIte]
        omega
      · have ha : flipPair u = ⟨u.val - 1, by omega⟩ := by
          simp only [flipPair, h0, h1, ↓reduceDIte]
        ext
        rw [ha]
        simp only [flipPair, show ¬ u.val - 1 = 0 by omega,
          show (u.val - 1) % 2 = 1 by omega, ↓reduceDIte]
        omega
  have hflip_eq_iff : ∀ u, flipPair u = u ↔ u = 0 := fun u => by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      by_cases h0 : u.val = 0
      · exact Fin.ext h0
      · by_cases h1 : u.val % 2 = 1 <;> simp only [flipPair, h0, h1, ↓reduceDIte] at hv <;> omega
    · rintro rfl; simp [flipPair]
  let e : Fin 2 × Fin (2 * m + 1) ≃ Fin (2 * (2 * m + 1)) := finProdFinEquiv
  let nbr₁ (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * (2 * m + 1))) :=
    match e.symm v with
    | (0, u) => .leaf (e (0, flipPair u))
    | (1, u) => .branch u fun w => .leaf (e (1, w))
  let nbr₂ (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * (2 * m + 1))) :=
    let (b, u) := e.symm v
    .leaf (e (if b = 0 then 1 else 0, u))
  let decode (v : Fin (2 * (2 * m + 1))) :
      QueryDecisionTree (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1)) :=
    .leaf (e.symm v).2
  refine ⟨⟨2 * (2 * m + 1), by omega, nbr₁, nbr₂, decode, ?_, fun _ => by simp [nbr₂],
    fun _ => by simp [decode], ?_⟩, rfl⟩
  · intro v
    rcases e.surjective v with ⟨⟨b, u⟩, rfl⟩
    fin_cases b
    · simp [nbr₁]
    · simpa [nbr₁] using QueryDecisionTree.depth_branch_le (d := 0) fun _ => le_rfl
  · intro f v hleaf
    set v₀ : Fin (2 * (2 * m + 1)) := ⟨0, by omega⟩
    have hv₀ : v₀ = e (0, 0) := Fin.ext (by simp [v₀, e, finProdFinEquiv])
    let n₁ (u : Fin (2 * (2 * m + 1))) := (nbr₁ u).eval f
    let n₂ (u : Fin (2 * (2 * m + 1))) := (nbr₂ u).eval f
    let edge (u w : Fin (2 * (2 * m + 1))) : Bool :=
      decide (u ≠ w ∧ (n₁ u = w ∨ n₂ u = w) ∧ (n₁ w = u ∨ n₂ w = u))
    have hn2_invol : ∀ w, n₂ (n₂ w) = w := fun w => by
      rcases e.surjective w with ⟨⟨b, u⟩, rfl⟩; fin_cases b <;> simp [n₂, nbr₂]
    have hn2_ne : ∀ w, w ≠ n₂ w := fun w => by
      rcases e.surjective w with ⟨⟨b, u⟩, rfl⟩; fin_cases b <;> simp [n₂, nbr₂]
    have hn1_ne_n2 : ∀ w, n₂ w ≠ n₁ w := fun w => by
      rcases e.surjective w with ⟨⟨b, u⟩, rfl⟩; fin_cases b <;> simp [n₁, n₂, nbr₁, nbr₂]
    have hodd_eq : (edge v (n₁ v) != (edge v (n₂ v) && decide (n₂ v ≠ n₁ v))) =
        !(edge v (n₁ v)) := by
      have he2 : edge v (n₂ v) = true := by simp [edge, hn2_ne v, hn2_invol v]
      rw [he2, decide_eq_true (hn1_ne_n2 v)]
      cases edge v (n₁ v) <;> rfl
    change ((edge v (n₁ v) != (edge v (n₂ v) && decide (n₂ v ≠ n₁ v))) ==
      decide (v ≠ v₀)) = true at hleaf
    rw [hodd_eq] at hleaf
    rcases e.surjective v with ⟨⟨b, u⟩, rfl⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hn1 : n₁ (e (0, u)) = e (0, flipPair u) := by simp [n₁, nbr₁]
      have hback : n₁ (n₁ (e (0, u))) = e (0, u) := by simp [hn1, n₁, nbr₁, hflip_invol]
      have hne_iff : e (0, u) ≠ n₁ (e (0, u)) ↔ e (0, u) ≠ v₀ := by
        simp only [hn1, hv₀, ne_eq, e.injective.eq_iff, Prod.mk.injEq, true_and, eq_comm (a := u),
          hflip_eq_iff]
      have he1 : edge (e (0, u)) (n₁ (e (0, u))) = decide (e (0, u) ≠ v₀) := by
        simp only [edge, hback, true_or, and_true, hne_iff]
      rw [he1] at hleaf
      cases decide (e (0, u) ≠ v₀) <;> simp at hleaf
    · have hne0 : e (1, u) ≠ v₀ := by simp [hv₀]
      simp only [hne0, ne_eq, not_false_eq_true, decide_true, beq_true, Bool.not_eq_true'] at hleaf
      change lonelyQueryProblem m f ((e.symm (e (1, u))).2)
      rw [Equiv.symm_apply_apply]
      by_contra hnot
      unfold lonelyQueryProblem at hnot
      push Not at hnot
      have ht : edge (e (1, u)) (n₁ (e (1, u))) = true := by
        simp [edge, n₁, nbr₁, hnot.1.symm, hnot.2]
      exact Bool.noConfusion (ht ▸ hleaf)

end LonelySeparation

/-! ### 2. `PPP^{dt} ⊄ PPAD^{dt}` via `algFPHP (n + 1) n ℚ` -/

section PigeonSeparation

variable {m n : ℕ} {R : Type*} [CommRing R]

private noncomputable def funcBranchEncoding (m n : ℕ) (R : Type*) [CommRing R] :
    QueryBranchEncoding (Fin m) (Fin n) (Fin m × Fin n) R where
  factor i j := X (i, j)
  totalDegree_factor_le i j := MvPolynomial.totalDegree_X_le (i, j)

private theorem exists_noncolliding_extension (hn : 2 ≤ n) (S : List (Fin (n + 1) × Fin n))
    (hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1))
    (a b : Fin (n + 1)) :
    ∃ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) ∧ ¬ pigeonQueryProblem n f (a, b) := by
  classical
  let h0 : Fin n := ⟨0, by omega⟩
  let h1 : Fin n := ⟨1, by omega⟩
  have h01 : h0 ≠ h1 := fun h => by have := congrArg Fin.val h; dsimp [h0, h1] at this; omega
  let other (j : Fin n) : Fin n := if j = h0 then h1 else h0
  have hother : ∀ j, other j ≠ j := fun j => by
    dsimp only [other]
    split_ifs with hj
    · exact hj ▸ h01.symm
    · exact Ne.symm hj
  let val (i : Fin (n + 1)) : Option (Fin n) :=
    if h : ∃ j, (i, j) ∈ S then some h.choose else none
  have hval_mem : ∀ {i j}, val i = some j → (i, j) ∈ S := by
    intro i j h
    dsimp only [val] at h
    split_ifs at h with hex
    · cases h; exact hex.choose_spec
  have hval_of_mem : ∀ p ∈ S, val p.1 = some p.2 := fun p hp => by
    have hex : ∃ j, (p.1, j) ∈ S := ⟨p.2, hp⟩
    simp only [val, hex, ↓reduceDIte, Option.some.injEq]
    exact (hpinj _ hex.choose_spec p hp).1 rfl
  let f (i : Fin (n + 1)) : Fin n :=
    match val i with
    | some j => j
    | none => if i = a then (val b).elim h0 other
              else if i = b then (val a).elim h1 other else h0
  refine ⟨f, fun p hp => by simp [f, hval_of_mem p hp], fun ⟨hab, hfab⟩ => ?_⟩
  cases ha : val a <;> cases hb : val b
  · exact h01 (by simpa [f, ha, hb, hab.symm] using hfab)
  · exact hother _ (by simpa [f, ha, hb] using hfab)
  · exact hother _ (by simpa [f, ha, hb, hab.symm] using hfab.symm)
  · exact hab ((hpinj _ (hval_mem ha) _ (hval_mem hb)).2 (by simpa [f, ha, hb] using hfab))

private theorem pigeon_leaf_ns (hn : 2 ≤ n) (solPair : Fin (n + 1) × Fin (n + 1))
    (S : List (Fin (n + 1) × Fin n))
    (hsound : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) →
      pigeonQueryProblem n f solPair) :
    ∃ P, NS.IsProof (algFPHP (n + 1) n R) P
        ((S.map fun p => (funcBranchEncoding (n + 1) n R).factor p.1 p.2).prod) ∧
      NS.degree (algFPHP (n + 1) n R) P ≤ S.length := by
  classical
  by_cases hconf_ex : ∃ p ∈ S, ∃ q ∈ S, (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  · obtain ⟨p, hp, q, hq, hconf⟩ := hconf_ex
    have hpq_ne : p ≠ q := by
      rcases hconf with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact fun h => h2 (congrArg Prod.snd h)
      · exact fun h => h1 (congrArg Prod.fst h)
    have hmem_ax : (X p * X q : MvPolynomial (Fin (n + 1) × Fin n) R) ∈ algFPHP (n + 1) n R := by
      rcases hconf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show q = (p.1, q.2) from Prod.ext h1.symm rfl]
        exact algPHPFunctionalityAxiom_mem_algFPHP p.1 h2
      · rw [show q = (q.1, p.2) from Prod.ext rfl h2.symm]
        exact algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h1 p.2)
    have hsub : ∀ r ∈ [p, q], r ∈ S := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption
    obtain ⟨cof, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
      (fun r : Fin (n + 1) × Fin n => (X r : MvPolynomial (Fin (n + 1) × Fin n) R))
      (fun r => MvPolynomial.totalDegree_X_le r) [p, q] S (by simp [hpq_ne]) hsub
    obtain ⟨idx, hidx⟩ := List.get_of_mem hmem_ax
    refine ⟨Pi.single idx cof, ?_, (NS.degree_single_le _ idx cof).trans ?_⟩
    · simp only [funcBranchEncoding, hqeq, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      exact hidx ▸ NS.IsProof.single_mul (algFPHP (n + 1) n R) idx cof
    · rw [hidx]
      have hd1 : (X p * X q : MvPolynomial (Fin (n + 1) × Fin n) R).totalDegree ≤ 2 := by
        total_degree
      simp only [List.length_cons, List.length_nil] at hqdeg
      omega
  · exfalso
    have hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1) :=
      fun p hp q hq =>
        ⟨fun h1 => Classical.byContradiction fun h2 => hconf_ex ⟨p, hp, q, hq, Or.inl ⟨h1, h2⟩⟩,
         fun h2 => Classical.byContradiction fun h1 => hconf_ex ⟨p, hp, q, hq, Or.inr ⟨h1, h2⟩⟩⟩
    obtain ⟨f, hfS, hnot⟩ := exists_noncolliding_extension hn S hpinj solPair.1 solPair.2
    exact hnot (hsound f hfS)

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Pigeon(n + 1, n)`** [BeameEtAl1998, §§3–4],
[GoosKamathRobereSokolov2019, §5]: for `2 ≤ n` and every commutative ring `R`, any black-box `PPAD`
reduction of depth `d` solving `pigeonQueryProblem n` induces a Nullstellensatz refutation of
`algFPHP (n + 1) n R` of degree at most `5 * d`. -/
theorem ns_refutableInDegree_algFPHP_of_ppad {n d : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) :
    NS.RefutableInDegree (algFPHP (n + 1) n R) (5 * d) := by
  have hstep : ∀ i : Fin (n + 1), ∃ P, NS.IsProof (algFPHP (n + 1) n R) P
      (1 - ∑ j : Fin n, (funcBranchEncoding (n + 1) n R).factor i j) ∧
      NS.degree (algFPHP (n + 1) n R) P ≤ 1 := fun i => by
    obtain ⟨idx, hidx⟩ := List.get_of_mem
      (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := n + 1) (n := n) (R := R) i))
    refine ⟨Pi.single idx 1, ?_, (NS.degree_single_le _ idx 1).trans ?_⟩
    · change NS.IsProof (algFPHP (n + 1) n R) (Pi.single idx 1) (algPHPPigeonPoly i)
      exact hidx ▸ NS.IsProof.single (algFPHP (n + 1) n R) idx
    · rw [hidx, MvPolynomial.totalDegree_one, add_zero]
      exact totalDegree_algPHPPigeonPoly_le i
  refine ppad_ns_refutation_of_joint_leaves (funcBranchEncoding (n + 1) n R) hstep red
    fun v bi bo solPair hcond => ?_
  have hdepth := depth_ppadJointTree_le red v
  obtain ⟨P, hP, hPd⟩ := exists_ns_prod_mul_indicatorPoly (funcBranchEncoding (n + 1) n R)
    (B := (ppadJointTree red v).depth) (fun S _ => pigeon_leaf_ns hn solPair S)
    (ppadJointTree red v) [] (by simp)
    (fun f _ hev => ppadJointTree_sound red v bi bo solPair hcond f hev)
  exact ⟨P, by simpa using hP, hPd.trans (by simpa using hdepth)⟩

/-- **Linear `PPAD^{dt}` lower bound for `Pigeon(n + 1, n)`** [BeameEtAl1998, §§3–4]: for `2 ≤ n`,
every black-box `PPAD` reduction of depth `d` solving `pigeonQueryProblem n` satisfies
`n + 1 ≤ 5 * d`. -/
theorem pigeon_ppad_depth_lower_bound {n d : ℕ} (hn : 2 ≤ n)
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) : n + 1 ≤ 5 * d := by
  by_contra hlt
  have href := (ns_refutableInDegree_algFPHP_of_ppad hn ℚ red).mono (e := n) (List.Subset.refl _)
    (by omega)
  exact NS.not_refutableInDegree_algFPHP (by omega) (by positivity : (n.factorial : ℚ) ≠ 0) href

/-- **Depth-`1` black-box `PPP` upper bound for `Pigeon(n + 1, n)`**: `pigeonQueryProblem n` admits
a depth-`1` black-box `PPP` reduction on `n + 1` vertices, witnessing `PPP^{dt} ⊄ PPAD^{dt}`
together with `pigeon_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPPReduction_pigeon (n : ℕ) :
    ∃ red : BlackBoxPPPReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) 1, red.numVerts = n + 1 := by
  refine ⟨⟨n + 1, Nat.succ_pos n,
    fun u => .branch u fun j => .leaf j.succ,
    fun u v => .leaf (u, v),
    fun _ => QueryDecisionTree.depth_branch_le fun _ => le_rfl,
    fun _ _ => by simp, ?_⟩, rfl⟩
  intro f u v h
  rcases h with h0 | ⟨hne, hcoll⟩
  · exact absurd h0 (Fin.succ_ne_zero (f u))
  · exact ⟨hne, Fin.succ_injective _ hcoll⟩

end PigeonSeparation

/-! ### 3. `PPA_3^{dt} ⊄ PPA^{dt}` via `Mod3Tseitin` and `NS(𝔽₂)` -/

section Mod3Separation

variable {σ R : Type*} [CommRing R]

private noncomputable def boolBranchEncoding (σ R : Type*) [CommRing R] :
    QueryBranchEncoding σ Bool σ R where
  factor v b := if b then X v else 1 - X v
  totalDegree_factor_le v b := by cases b <;> dsimp <;> total_degree

private theorem sum_boolBranchEncoding (v : σ) :
    ∑ b : Bool, (boolBranchEncoding σ R).factor v b = 1 := by
  simp [boolBranchEncoding]

private theorem two_eq_zero_mvPoly {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    (2 : MvPolynomial σ K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (σ := σ)), h2, map_zero]

private theorem clause_toBoolPoly_eq_prod_boolFactor (c : Clause σ) :
    c.toBoolPoly R = ((c.map fun l => (l.1, !l.2)).map
      fun p => (boolBranchEncoding σ R).factor p.1 p.2).prod := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.map_cons, List.map_cons, List.prod_cons, ih]
    congr 1
    obtain ⟨v, b⟩ := l
    cases b <;> simp [Literal.truthPoly, boolBranchEncoding]

private theorem cnf_leaf_ns [Fintype σ] {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {φ : CNF σ} (hnd : ∀ cl ∈ φ, (cl.map Prod.fst).Nodup) (c : Clause σ) (S : List (σ × Bool))
    (hsound : ∀ x : σ → Bool, (∀ p ∈ S, x p.1 = p.2) → cnfQueryProblem φ x c) :
    ∃ P, NS.IsProof (φ.toBoolPolys K ++ boolAxioms σ K) P
        ((S.map fun p => (boolBranchEncoding σ K).factor p.1 p.2).prod) ∧
      NS.degree (φ.toBoolPolys K ++ boolAxioms σ K) P ≤ S.length := by
  classical
  let enc := boolBranchEncoding σ K
  by_cases hinc : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
  · obtain ⟨v, ht, hf⟩ := hinc
    have hsub : ∀ p ∈ [(v, true), (v, false)], p ∈ S := fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
    obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
      (fun p : σ × Bool => enc.factor p.1 p.2) (fun p => enc.totalDegree_factor_le p.1 p.2)
      [(v, true), (v, false)] S (by simp) hsub
    have hbool_eq : enc.factor v true * enc.factor v false = boolAxiom v := by
      simp only [enc, boolBranchEncoding, ↓reduceIte, Bool.false_eq_true, boolAxiom]
      have h2p : (2 : MvPolynomial σ K) = 0 := two_eq_zero_mvPoly h2
      linear_combination -X v ^ 2 * h2p + X v * h2p
    obtain ⟨idx, hidx⟩ := List.get_of_mem
      (List.mem_append_right (φ.toBoolPolys K) (boolAxiom_mem_boolAxioms (R := K) v))
    refine ⟨Pi.single idx q, ?_, (NS.degree_single_le _ idx q).trans ?_⟩
    · rw [hqeq]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hbool_eq]
      exact hidx ▸ NS.IsProof.single_mul _ idx q
    · rw [hidx]
      have hd1 := totalDegree_boolAxiom_le (R := K) v
      simp only [List.length_cons, List.length_nil] at hqdeg
      omega
  · push Not at hinc
    let x₀ : σ → Bool := fun v => decide ((v, true) ∈ S)
    have hx₀ : ∀ p ∈ S, x₀ p.1 = p.2 := fun ⟨v, b⟩ hp => by
      cases b
      · exact decide_eq_false fun ht => hinc v ht hp
      · simp [x₀, hp]
    have hc_mem : c ∈ φ := (hsound x₀ hx₀).1
    have hlits : ∀ l ∈ c, (l.1, !l.2) ∈ S := fun ⟨v, b⟩ hl => by
      by_contra hnot
      let x₁ : σ → Bool := fun w => if w = v then b else x₀ w
      have hx₁ : ∀ p ∈ S, x₁ p.1 = p.2 := fun ⟨w, bw⟩ hp => by
        dsimp only [x₁]
        split_ifs with hw
        · subst hw
          cases b <;> cases bw <;> first | rfl | exact absurd hp hnot
        · exact hx₀ (w, bw) hp
      have htrue : c.eval x₁ = true :=
        (Clause.eval_eq_true_iff x₁ c).mpr ⟨(v, b), hl, by simp [x₁]⟩
      exact Bool.noConfusion (htrue.symm.trans (hsound x₁ hx₁).2)
    let L₁ : List (σ × Bool) := c.map fun l => (l.1, !l.2)
    have hL₁_nd : L₁.Nodup := List.Nodup.of_map Prod.fst <| by
      simpa only [L₁, List.map_map, Function.comp_def] using hnd c hc_mem
    have hL₁_sub : ∀ p ∈ L₁, p ∈ S := fun p hp => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact hlits l hl
    obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset
      (fun p : σ × Bool => enc.factor p.1 p.2) (fun p => enc.totalDegree_factor_le p.1 p.2)
      L₁ S hL₁_nd hL₁_sub
    obtain ⟨idx, hidx⟩ := List.get_of_mem
      (List.mem_append_left (boolAxioms σ K) (List.mem_map.mpr ⟨c, hc_mem, rfl⟩))
    refine ⟨Pi.single idx q, ?_, (NS.degree_single_le _ idx q).trans ?_⟩
    · rw [hqeq, ← clause_toBoolPoly_eq_prod_boolFactor]
      exact hidx ▸ NS.IsProof.single_mul _ idx q
    · rw [hidx]
      have hd1 := Clause.totalDegree_toBoolPoly_le (R := K) c
      simp only [L₁, List.length_map] at hqdeg
      omega

private theorem ppa_sum_defect_eq_one {K : Type*} [CommRing K] (h2 : (2 : K) = 0) {n : ℕ}
    (hn : 0 < n) (L : Fin n → Fin n → MvPolynomial σ K) :
    ∑ w : Fin n, ((if w = ⟨0, hn⟩ then (1 : MvPolynomial σ K) else 0) +
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w) = 1 := by
  classical
  have h1 : ∑ w : Fin n, (if w = ⟨0, hn⟩ then (1 : MvPolynomial σ K) else 0) = 1 := by simp
  have h2s : ∑ w : Fin n, ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w = 0 := by
    let g (w u : Fin n) : MvPolynomial σ K := if w < u then L w u * L u w else 0
    have hdouble : ∑ w : Fin n, ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
        ∑ w : Fin n, ∑ u : Fin n, (g w u + g u w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hwu : w = u
      · subst hwu; simp [g]
      · rcases lt_or_gt_of_ne hwu with hlt | hgt
        · simp [g, hlt, not_lt.mpr hlt.le, hlt.ne']
        · simp [g, hgt, not_lt.mpr hgt.le, hgt.ne, mul_comm]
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
    indicatorPoly (boolBranchEncoding σ K)
      ((nbr₁ w).bind fun v₁ => (nbr₂ w).bind fun v₂ => (e₁Tree v₁).bind fun e₁ =>
        (e₂Tree v₁ v₂).bind fun e₂ =>
          (decode w).map fun c' => (((e₁ != e₂) == decide (w ≠ v₀)), c')) (true, c) =
      (∑ v₁ : Fin n, ∑ v₂ : Fin n,
        indicatorPoly (boolBranchEncoding σ K) (nbr₁ w) v₁ *
          indicatorPoly (boolBranchEncoding σ K) (nbr₂ w) v₂ *
          ((if w = v₀ then 1 else 0) +
            indicatorPoly (boolBranchEncoding σ K) (e₁Tree v₁) true +
            indicatorPoly (boolBranchEncoding σ K) (e₂Tree v₁ v₂) true)) *
        indicatorPoly (boolBranchEncoding σ K) (decode w) c := by
  let enc := boolBranchEncoding σ K
  rw [indicatorPoly_bind]
  simp_rw [indicatorPoly_bind, indicatorPoly_map_pair_left, Fintype.sum_bool]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  have he1f : indicatorPoly enc (e₁Tree v₁) false = 1 - indicatorPoly enc (e₁Tree v₁) true := by
    have h := sum_indicatorPoly_eq_one enc sum_boolBranchEncoding (e₁Tree v₁)
    rw [Fintype.sum_bool] at h
    linear_combination h
  have he2f : indicatorPoly enc (e₂Tree v₁ v₂) false =
      1 - indicatorPoly enc (e₂Tree v₁ v₂) true := by
    have h := sum_indicatorPoly_eq_one enc sum_boolBranchEncoding (e₂Tree v₁ v₂)
    rw [Fintype.sum_bool] at h
    linear_combination h
  rw [he1f, he2f]
  linear_combination indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) v₂ *
    indicatorPoly enc (decode w) c *
    char2_bool_parity_combine h2 (w := w) (v₀ := v₀)
      (indicatorPoly enc (e₁Tree v₁) true) (indicatorPoly enc (e₂Tree v₁ v₂) true)

private theorem ppa_defect_eq_sum_leafCheck {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    [DecidableEq σ] {n : ℕ} (v₀ w : Fin n)
    (nbr₁ nbr₂ : Fin n → QueryDecisionTree σ Bool (Fin n))
    (decode : Fin n → QueryDecisionTree σ Bool (Clause σ)) :
    let enc := boolBranchEncoding σ K
    let listsTree (u z : Fin n) : QueryDecisionTree σ Bool Bool :=
      (nbr₁ u).bind fun a => if a = z then .leaf true else (nbr₂ u).map fun b => decide (b = z)
    let L (u z : Fin n) : MvPolynomial σ K := indicatorPoly enc (listsTree u z) true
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
      ∑ c ∈ (decode w).leaves, indicatorPoly enc leafCheck (true, c) := by
  classical
  intro enc listsTree L e₁Tree e₂Tree leafCheck
  have hsum1 (t : QueryDecisionTree σ Bool (Fin n)) : ∑ y : Fin n, indicatorPoly enc t y = 1 :=
    sum_indicatorPoly_eq_one enc (sum_boolBranchEncoding (σ := σ) (R := K)) t
  have hL_expand (u : Fin n) : L w u = indicatorPoly enc (nbr₁ w) u +
      ∑ v₁ ∈ Finset.univ.filter (fun v₁ => v₁ ≠ u),
        indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) u := by
    dsimp only [L, listsTree]
    rw [indicatorPoly_bind, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [↓reduceIte, indicatorPoly, mul_one]
    congr 1
    refine Finset.sum_congr (by ext v₁; simp [Finset.mem_erase]) fun v₁ hv₁ => ?_
    simp [(Finset.mem_filter.mp hv₁).2, indicatorPoly_map_decide]
  have h1 : ∑ v₁ : Fin n, ∑ v₂ : Fin n, indicatorPoly enc (nbr₁ w) v₁ *
      indicatorPoly enc (nbr₂ w) v₂ * indicatorPoly enc (e₁Tree v₁) true =
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), indicatorPoly enc (nbr₁ w) u * L u w := by
    have hinner (v₁ : Fin n) : ∑ v₂ : Fin n, indicatorPoly enc (nbr₁ w) v₁ *
        indicatorPoly enc (nbr₂ w) v₂ * indicatorPoly enc (e₁Tree v₁) true =
        indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (e₁Tree v₁) true := by
      calc _ = indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (e₁Tree v₁) true *
            ∑ v₂ : Fin n, indicatorPoly enc (nbr₂ w) v₂ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hsum1, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by
      by_cases hu : u = w <;> simp [hu, e₁Tree, indicatorPoly, L]
  have h2e : ∑ v₁ : Fin n, ∑ v₂ : Fin n, indicatorPoly enc (nbr₁ w) v₁ *
      indicatorPoly enc (nbr₂ w) v₂ * indicatorPoly enc (e₂Tree v₁ v₂) true =
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w),
        (∑ v₁ ∈ Finset.univ.filter (fun v₁ => v₁ ≠ u),
          indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) u) * L u w := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = w
    · simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun v₁ _ => by simp [e₂Tree, indicatorPoly]
    · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v₁ _ => by
        by_cases hv₁ : v₁ = u
        · simp [hv₁, e₂Tree, indicatorPoly]
        · have hnot : ¬ (u = w ∨ u = v₁) := by tauto
          simp [hv₁, hnot, e₂Tree, L]
  have hones : ∑ v₁ : Fin n, ∑ v₂ : Fin n,
      indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) v₂ = 1 := by
    simp_rw [← Finset.mul_sum, hsum1, mul_one, hsum1]
  dsimp only [leafCheck, enc]
  simp_rw [ppa_leafCheck_ind h2 v₀ w nbr₁ nbr₂ decode e₁Tree e₂Tree, ← Finset.mul_sum,
    sum_leaves_indicatorPoly_eq_one (boolBranchEncoding σ K) sum_boolBranchEncoding, mul_one]
  calc (if w = v₀ then (1 : MvPolynomial σ K) else 0) +
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w
      = (∑ v₁ : Fin n, ∑ v₂ : Fin n, indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) v₂ *
          (if w = v₀ then 1 else 0)) +
        ∑ v₁ : Fin n, ∑ v₂ : Fin n, indicatorPoly enc (nbr₁ w) v₁ * indicatorPoly enc (nbr₂ w) v₂ *
          (indicatorPoly enc (e₁Tree v₁) true + indicatorPoly enc (e₂Tree v₁ v₂) true) := by
        congr 1
        · simp_rw [← Finset.sum_mul]
          rw [hones, one_mul]
        · simp_rw [mul_add, Finset.sum_add_distrib]
          rw [h1, h2e, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [← add_mul, ← hL_expand u]
    _ = _ := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring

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
  let enc := boolBranchEncoding σ K
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  let listsTree (u w : Fin red.numVerts) : QueryDecisionTree σ Bool Bool :=
    (red.nbr₁ u).bind fun a =>
      if a = w then .leaf true else (red.nbr₂ u).map fun b => decide (b = w)
  let L (u w : Fin red.numVerts) : MvPolynomial σ K := indicatorPoly enc (listsTree u w) true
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
      (red.nbr₁ w).bind fun v₁ => (red.nbr₂ w).bind fun v₂ => (e₁Tree v₁).bind fun e₁ =>
        (e₂Tree v₁ v₂).bind fun e₂ =>
          (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)
    have hdepth_lists (u z : Fin red.numVerts) : (listsTree u z).depth ≤ 2 * d :=
      (QueryDecisionTree.depth_bind_le (red.nbr₁ u) _ (d₂ := d)
        fun a => by split_ifs <;> simp [red.nbr₂_depth]).trans
        ((Nat.add_le_add_right (red.nbr₁_depth u) d).trans (by omega))
    have hdepth_leafCheck : leafCheck.depth ≤ 7 * d := by
      have he1 (v₁ : Fin red.numVerts) : (e₁Tree v₁).depth ≤ 2 * d := by
        dsimp only [e₁Tree]
        split_ifs <;> simp [hdepth_lists]
      have he2 (v₁ v₂ : Fin red.numVerts) : (e₂Tree v₁ v₂).depth ≤ 2 * d := by
        dsimp only [e₂Tree]
        split_ifs <;> simp [hdepth_lists]
      refine (QueryDecisionTree.depth_bind_le _ _ (d₂ := 6 * d) fun v₁ =>
        (QueryDecisionTree.depth_bind_le _ _ (d₂ := 5 * d) fun v₂ =>
          (QueryDecisionTree.depth_bind_le _ _ (d₂ := 3 * d) fun e₁ =>
            (QueryDecisionTree.depth_bind_le _ _ (d₂ := d) fun _ =>
              (QueryDecisionTree.depth_map _ _).le.trans (red.decode_depth w)).trans
              ((Nat.add_le_add_right (he2 v₁ v₂) d).trans (by omega))).trans
            ((Nat.add_le_add_right (he1 v₁) (3 * d)).trans (by omega))).trans
          ((Nat.add_le_add_right (red.nbr₂_depth w) (5 * d)).trans (by omega))).trans
        ((Nat.add_le_add_right (red.nbr₁_depth w) (6 * d)).trans (by omega))
    have hleaf_each (c : Clause σ) :
        ∃ P, NS.IsProof (φ.toBoolPolys K ++ boolAxioms σ K) P
            (indicatorPoly enc leafCheck (true, c)) ∧
          NS.degree (φ.toBoolPolys K ++ boolAxioms σ K) P ≤ 7 * d := by
      have hsound : ∀ x : σ → Bool, (∀ p ∈ ([] : List (σ × Bool)), x p.1 = p.2) →
          leafCheck.eval x = (true, c) → cnfQueryProblem φ x c := fun x _ hev => by
        simp only [leafCheck, QueryDecisionTree.eval_bind, QueryDecisionTree.eval_map,
          Prod.mk.injEq] at hev
        obtain ⟨hpar, hc_eq⟩ := hev
        rw [← hc_eq]
        refine red.sound x w ?_
        have hlists (u z : Fin red.numVerts) : (listsTree u z).eval x =
            decide ((red.nbr₁ u).eval x = z ∨ (red.nbr₂ u).eval x = z) := by
          dsimp only [listsTree]
          simp only [QueryDecisionTree.eval_bind]
          by_cases h1 : (red.nbr₁ u).eval x = z <;> simp [h1]
        have he1 : (e₁Tree ((red.nbr₁ w).eval x)).eval x =
            decide (w ≠ (red.nbr₁ w).eval x ∧
              ((red.nbr₁ w).eval x = (red.nbr₁ w).eval x ∨
                (red.nbr₂ w).eval x = (red.nbr₁ w).eval x) ∧
              ((red.nbr₁ ((red.nbr₁ w).eval x)).eval x = w ∨
                (red.nbr₂ ((red.nbr₁ w).eval x)).eval x = w)) := by
          dsimp only [e₁Tree]
          by_cases h1 : (red.nbr₁ w).eval x = w
          · simp [h1]
          · simp [h1, hlists, Ne.symm h1]
        have he2 : (e₂Tree ((red.nbr₁ w).eval x) ((red.nbr₂ w).eval x)).eval x =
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
            simp [h2e.1, h2e.2, hlists, Ne.symm h2e.1]
        rwa [he1, he2] at hpar
      obtain ⟨P, hP, hPd⟩ := exists_ns_prod_mul_indicatorPoly enc (B := leafCheck.depth)
        (fun S _ => cnf_leaf_ns h2 hnd c S) leafCheck [] (by simp) hsound
      exact ⟨P, by simpa using hP, hPd.trans (by simpa using hdepth_leafCheck)⟩
    choose Pc hPc hPcd using hleaf_each
    dsimp only [defect, L, listsTree]
    rw [ppa_defect_eq_sum_leafCheck h2 v₀ w red.nbr₁ red.nbr₂ red.decode]
    exact ⟨fun i => ∑ c ∈ (red.decode w).leaves, Pc c i,
      NS.IsProof.sum (red.decode w).leaves fun c _ => hPc c,
      NS.degree_sum_le _ (red.decode w).leaves Pc fun c _ => hPcd c⟩
  choose P hP hPd using hdef_ns
  exact ⟨fun i => ∑ w : Fin red.numVerts, P w i,
    hsum_defect ▸ NS.IsProof.sum Finset.univ fun w _ => hP w,
    NS.degree_sum_le _ Finset.univ P fun w _ => hPd w⟩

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
  have h3 : (3 : ZMod 2) ≠ 0 := one_ne_zero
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

/-- Query both Boolean variables `(e, 0)` and `(e, 1)` for every edge `e ∈ edges`, populating a
partial assignment in `2 * edges.length` queries. -/
private def queryEdgeAssign {E : Type*} [DecidableEq E] :
    List E → (E × Fin 2 → Bool) → QueryDecisionTree (E × Fin 2) Bool (E × Fin 2 → Bool)
  | [], a => .leaf a
  | e :: rest, a =>
      .branch (e, 0) fun b0 => .branch (e, 1) fun b1 =>
        queryEdgeAssign rest fun p => if p = (e, 0) then b0 else if p = (e, 1) then b1 else a p

private theorem depth_queryEdgeAssign {E : Type*} [DecidableEq E] (edges : List E)
    (a : E × Fin 2 → Bool) : (queryEdgeAssign edges a).depth ≤ 2 * edges.length := by
  induction edges generalizing a with
  | nil => simp [queryEdgeAssign]
  | cons e rest ih =>
    simp only [queryEdgeAssign, List.length_cons]
    refine (QueryDecisionTree.depth_branch_le (d := 2 * rest.length + 1) fun _ =>
      QueryDecisionTree.depth_branch_le (d := 2 * rest.length) fun _ => ih _).trans (by omega)

private theorem eval_queryEdgeAssign {E : Type*} [DecidableEq E] (edges : List E)
    (a x : E × Fin 2 → Bool) (p : E × Fin 2) :
    (queryEdgeAssign edges a).eval x p = if p.1 ∈ edges then x p else a p := by
  induction edges generalizing a with
  | nil => simp [queryEdgeAssign]
  | cons e rest ih =>
    simp only [queryEdgeAssign, QueryDecisionTree.eval_branch, ih, List.mem_cons]
    by_cases hr : p.1 ∈ rest
    · simp [hr]
    · simp only [hr, or_false, ↓reduceIte]
      rcases p with ⟨e', i⟩
      by_cases he : e' = e
      · subst he; fin_cases i <;> simp
      · simp [he]

private noncomputable def mod3TseitinOtherEnd {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n)
    (ed : Fin m) : Fin n :=
  if h : v ∈ ends ed then h.other else v

private def mod3DecodeBits (b0 b1 : Bool) : ZMod 3 :=
  if b0 then 1 else if b1 then 2 else 0

private noncomputable def mod3PrefixSum {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n)
    (r : ℕ) (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
  (((Multigraph.incidence ends v).toList.take r).map fun ed =>
    modQIncSign 3 ends v ed * mod3DecodeBits (x (ed, 0)) (x (ed, 1))).sum

private noncomputable def mod3EdgeWt {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n) (r : ℕ)
    (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
  let incV := (Multigraph.incidence ends v).toList
  if hr : r < incV.length then
    modQIncSign 3 ends v incV[r] * mod3DecodeBits (x (incV[r], 0)) (x (incV[r], 1))
  else 0

private noncomputable def mod3PortTarget {n m M : ℕ} (hM : 0 < M) (ends : Fin m → Sym2 (Fin n))
    (u : Fin (n * M)) (j : Fin 3) :
    QueryDecisionTree (Fin m × Fin 2) Bool (Fin (n * M) × Fin 3) :=
  let v := (finProdFinEquiv.symm u).1
  let t := (finProdFinEquiv.symm u).2
  let incV := (Multigraph.incidence ends v).toList
  match j with
  | ⟨0, _⟩ =>
    if ht : t.val < incV.length then
      let ed := incV[t.val]
      let w := mod3TseitinOtherEnd ends v ed
      let incW := (Multigraph.incidence ends w).toList
      let j' : Fin M := if hj : incW.idxOf ed < M then ⟨incW.idxOf ed, hj⟩ else ⟨0, hM⟩
      .leaf (finProdFinEquiv (w, j'), 0)
    else .leaf (u, 0)
  | ⟨1, _⟩ =>
    if ht : 0 < t.val then .leaf (finProdFinEquiv (v, ⟨t.val - 1, by omega⟩), 2) else .leaf (u, 1)
  | ⟨2, _⟩ =>
    if ht : t.val + 1 < M then .leaf (finProdFinEquiv (v, ⟨t.val + 1, ht⟩), 1) else .leaf (u, 2)

private noncomputable def mod3PortWeight {n m M : ℕ} (ends : Fin m → Sym2 (Fin n))
    (χ : Fin n → ZMod 3) (u : Fin (n * M)) (j : Fin 3) :
    QueryDecisionTree (Fin m × Fin 2) Bool (ZMod 3) :=
  let v := (finProdFinEquiv.symm u).1
  let t := (finProdFinEquiv.symm u).2
  let incV := (Multigraph.incidence ends v).toList
  match j with
  | ⟨0, _⟩ =>
    if ht : t.val < incV.length then
      .branch (incV[t.val], 0) fun b0 => .branch (incV[t.val], 1) fun b1 =>
        .leaf (modQIncSign 3 ends v incV[t.val] * mod3DecodeBits b0 b1)
    else .leaf 0
  | ⟨1, _⟩ =>
    if 0 < t.val then
      (queryEdgeAssign (incV.take t.val) (fun _ => false)).map fun xL =>
        -(χ v - mod3PrefixSum ends v t.val xL)
    else .leaf 0
  | ⟨2, _⟩ =>
    if t.val + 1 < M then
      (queryEdgeAssign (incV.take (t.val + 1)) (fun _ => false)).map fun xL =>
        χ v - mod3PrefixSum ends v (t.val + 1) xL
    else .leaf 0

private noncomputable def mod3Decode {n m M : ℕ} (ends : Fin m → Sym2 (Fin n))
    (χ : Fin n → ZMod 3) (u : Fin (n * M)) :
    QueryDecisionTree (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2)) :=
  let v := (finProdFinEquiv.symm u).1
  (queryEdgeAssign (Multigraph.incidence ends v).toList (fun _ => false)).map fun xL =>
    ((CNF.mod3TseitinFormula ends χ).find? fun c =>
      c.all (fun ⟨⟨ed, _⟩, _⟩ => decide (ed ∈ Multigraph.incidence ends v)) && !c.eval xL).getD []

private theorem mod3OtherEnd_spec {n m : ℕ} {ends : Fin m → Sym2 (Fin n)} {v : Fin n} {ed : Fin m}
    (he : ed ∈ Multigraph.incidence ends v) :
    mod3TseitinOtherEnd ends v ed ≠ v ∧
      ed ∈ Multigraph.incidence ends (mod3TseitinOtherEnd ends v ed) ∧
      mod3TseitinOtherEnd ends (mod3TseitinOtherEnd ends v ed) ed = v ∧
      mod3TseitinOtherEnd ends v ed ∈ ends ed := by
  obtain ⟨hv, hnd⟩ := Multigraph.mem_incidence.mp he
  have hoth_mem : hv.other ∈ ends ed := by
    have h := Sym2.mem_mk_right v hv.other
    rwa [Sym2.other_spec hv] at h
  have hne : hv.other ≠ v := fun h => hnd ((h ▸ Sym2.other_spec hv) ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hoth_eq : mod3TseitinOtherEnd ends v ed = hv.other := by simp [mod3TseitinOtherEnd, hv]
  refine ⟨hoth_eq ▸ hne, Multigraph.mem_incidence.mpr ⟨hoth_eq ▸ hoth_mem, hnd⟩, ?_,
    hoth_eq ▸ hoth_mem⟩
  rw [hoth_eq]
  simp only [mod3TseitinOtherEnd, hoth_mem, ↓reduceDIte]
  exact sym2_other_other hnd hv hoth_mem

private theorem mod3PrefixSum_eval_queryEdgeAssign {n m : ℕ} (ends : Fin m → Sym2 (Fin n))
    (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool) :
    mod3PrefixSum ends v r
      ((queryEdgeAssign ((Multigraph.incidence ends v).toList.take r) (fun _ => false)).eval x) =
      mod3PrefixSum ends v r x := by
  dsimp only [mod3PrefixSum]
  congr 1
  exact List.map_congr_left fun ed hed => by simp [eval_queryEdgeAssign, hed]

private theorem mod3PrefixSum_succ {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n) (r : ℕ)
    (x : Fin m × Fin 2 → Bool) :
    mod3PrefixSum ends v (r + 1) x = mod3PrefixSum ends v r x + mod3EdgeWt ends v r x := by
  dsimp only [mod3PrefixSum, mod3EdgeWt]
  rw [List.take_add_one]
  by_cases hr : r < (Multigraph.incidence ends v).toList.length
  · rw [List.getElem?_eq_getElem hr]
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hr, ↓reduceDIte]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.toList_none, List.append_nil, hr, ↓reduceDIte, add_zero]

private theorem clause_eval_eq_of_eq_on {σ : Type*} {x₁ x₂ : σ → Bool} {c : Clause σ}
    (h : ∀ l ∈ c, x₁ l.1 = x₂ l.1) : c.eval x₁ = c.eval x₂ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [Clause.eval_cons, Literal.eval, h l (List.mem_cons_self ..),
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

private theorem depth_mod3PortWeight_le {n m M k : ℕ} {ends : Fin m → Sym2 (Fin n)}
    (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) (χ : Fin n → ZMod 3) (u : Fin (n * M))
    (j : Fin 3) : (mod3PortWeight (M := M) ends χ u j).depth ≤ 2 * k := by
  have hlen : (Multigraph.incidence ends (finProdFinEquiv.symm u).1).toList.length ≤ k := by
    simpa using hk (finProdFinEquiv.symm u).1
  fin_cases j <;> dsimp only [mod3PortWeight] <;> split_ifs with ht
  · exact (QueryDecisionTree.depth_branch_le (d := 1) fun _ =>
      QueryDecisionTree.depth_branch_le (d := 0) fun _ => le_rfl).trans (by omega)
  · simp
  · exact (QueryDecisionTree.depth_map _ _).le.trans
      ((depth_queryEdgeAssign _ _).trans (by simp only [List.length_take]; omega))
  · simp
  · exact (QueryDecisionTree.depth_map _ _).le.trans
      ((depth_queryEdgeAssign _ _).trans (by simp only [List.length_take]; omega))
  · simp

private theorem depth_mod3Decode_le {n m M k : ℕ} {ends : Fin m → Sym2 (Fin n)}
    (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) (χ : Fin n → ZMod 3) (u : Fin (n * M)) :
    (mod3Decode (M := M) ends χ u).depth ≤ 2 * k := by
  have hlen : (Multigraph.incidence ends (finProdFinEquiv.symm u).1).toList.length ≤ k := by
    simpa using hk (finProdFinEquiv.symm u).1
  exact (QueryDecisionTree.depth_map _ _).le.trans ((depth_queryEdgeAssign _ _).trans (by omega))

/-- **Constant-depth canonical degree-`3` black-box `PPA_3` upper bound for `Mod₃`-Tseitin**: on
any multigraph on `Fin n` (`n ≥ 1`) with max vertex degree at most `k` and unit charge at vertex
`0`, `cnfQueryProblem (CNF.mod3TseitinFormula ends χ)` admits a `BlackBoxPPA3Reduction` (with
fixed degree `3`, `Fin 3` ports) on `n * max 1 k` vertices of query depth at most `2 * k`. Combined
with `exists_expander_mod3Tseitin_ppa_depth_lower_bound`, this witnesses `PPA_3^{dt} ⊄ PPA^{dt}`
(`240` vs `Ω(n)`). -/
theorem exists_blackBoxPPA3Reduction_mod3Tseitin {n m k : ℕ} (hn : 1 ≤ n)
    (ends : Fin m → Sym2 (Fin n)) (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) :
    ∃ red : BlackBoxPPA3Reduction (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2))
      (cnfQueryProblem (CNF.mod3TseitinFormula ends
        (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0))) (2 * k),
      red.numVerts = n * max 1 k := by
  classical
  let χ : Fin n → ZMod 3 := fun v => if v = ⟨0, by omega⟩ then 1 else 0
  let M : ℕ := max 1 k
  have hM_pos : 0 < M := by omega
  have hnum_pos : 0 < n * M := Nat.mul_pos hn hM_pos
  have hinc_len (v : Fin n) : (Multigraph.incidence ends v).toList.length ≤ k := by simpa using hk v
  refine ⟨⟨n * M, hnum_pos, mod3PortTarget hM_pos ends, mod3PortWeight (M := M) ends χ,
    mod3Decode (M := M) ends χ,
    fun u j => by fin_cases j <;> dsimp only [mod3PortTarget] <;> split_ifs <;> simp,
    depth_mod3PortWeight_le hk χ, depth_mod3Decode_le hk χ, ?_⟩, rfl⟩
  intro x u hdiv
  rcases finProdFinEquiv.surjective u with ⟨⟨v, t⟩, rfl⟩
  let pt := mod3PortTarget hM_pos ends
  let pw := mod3PortWeight (M := M) ends χ
  let activeWeight (u' : Fin (n * M)) (j : Fin 3) : ZMod 3 :=
    let tgt := (pt u' j).eval x
    let c := (pw u' j).eval x
    if tgt ≠ (u', j) ∧ (pt tgt.1 tgt.2).eval x = (u', j) ∧ (pw tgt.1 tgt.2).eval x = -c then c
    else 0
  have hact_of {j j' : Fin 3} {u' : Fin (n * M)} {c : ZMod 3}
      (htgt : (pt (finProdFinEquiv (v, t)) j).eval x = (u', j'))
      (hwt : (pw (finProdFinEquiv (v, t)) j).eval x = c)
      (hne : (u', j') ≠ (finProdFinEquiv (v, t), j))
      (hbt : (pt u' j').eval x = (finProdFinEquiv (v, t), j))
      (hbw : (pw u' j').eval x = -c) : activeWeight (finProdFinEquiv (v, t)) j = c := by
    dsimp only [activeWeight]
    rw [htgt, hwt, hbt, hbw, ite_eq_left ⟨hne, rfl, rfl⟩]
  have hact0 : activeWeight (finProdFinEquiv (v, t)) 0 = mod3EdgeWt ends v t.val x := by
    by_cases ht : t.val < (Multigraph.incidence ends v).toList.length
    · set ed := (Multigraph.incidence ends v).toList[t.val]
      have he_mem : ed ∈ Multigraph.incidence ends v := Finset.mem_toList.mp (List.getElem_mem ht)
      obtain ⟨hne_wv, he_w, hback, hw_ends⟩ := mod3OtherEnd_spec he_mem
      set w := mod3TseitinOtherEnd ends v ed
      have hj'_lt := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr he_w)
      have hj'_M : (Multigraph.incidence ends w).toList.idxOf ed < M :=
        hj'_lt.trans_le ((hinc_len w).trans (le_max_right 1 k))
      let j' : Fin M := ⟨(Multigraph.incidence ends w).toList.idxOf ed, hj'_M⟩
      have hge : (Multigraph.incidence ends w).toList[j'.val]'hj'_lt = ed :=
        List.getElem_idxOf hj'_lt
      have hidx : (Multigraph.incidence ends v).toList.idxOf ed = t.val :=
        (Finset.nodup_toList _).idxOf_getElem t.val ht
      refine hact_of (u' := finProdFinEquiv (w, j')) (j' := 0)
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, ht, hj'_M, ↓reduceDIte,
              QueryDecisionTree.eval_leaf, ed, w, j'])
        (by simp only [pw, mod3PortWeight, mod3EdgeWt, Equiv.symm_apply_apply, ht, ↓reduceDIte,
              QueryDecisionTree.eval_branch, QueryDecisionTree.eval_leaf])
        (by simp only [ne_eq, Prod.mk.injEq, finProdFinEquiv.injective.eq_iff, hne_wv, false_and,
              not_false_eq_true])
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, show j'.val < _ from hj'_lt,
              ↓reduceDIte, hge, hback, hidx, t.isLt, QueryDecisionTree.eval_leaf, Fin.eta])
        (by simp only [pw, mod3PortWeight, mod3EdgeWt, Equiv.symm_apply_apply,
              show j'.val < _ from hj'_lt, ht, ↓reduceDIte, QueryDecisionTree.eval_branch,
              QueryDecisionTree.eval_leaf, hge]
            rw [modQIncSign_other_eq_neg 3 hne_wv.symm (Multigraph.mem_incidence.mp he_mem).1
              hw_ends, neg_mul])
    · simp only [activeWeight, pt, mod3PortTarget, mod3EdgeWt, Equiv.symm_apply_apply, ht,
        ↓reduceDIte, QueryDecisionTree.eval_leaf, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  have hact1 : activeWeight (finProdFinEquiv (v, t)) 1 =
      if 0 < t.val then -(χ v - mod3PrefixSum ends v t.val x) else 0 := by
    by_cases ht : 0 < t.val
    · let t' : Fin M := ⟨t.val - 1, by omega⟩
      have ht' : t'.val + 1 = t.val := by
        dsimp [t']
        omega
      rw [ite_eq_left ht]
      exact hact_of (u' := finProdFinEquiv (v, t')) (j' := 2)
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, ht, ↓reduceDIte,
              QueryDecisionTree.eval_leaf, t'])
        (by simp only [pw, mod3PortWeight, Equiv.symm_apply_apply, ht, ↓reduceIte,
              QueryDecisionTree.eval_map, mod3PrefixSum_eval_queryEdgeAssign])
        (by simp)
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, show t'.val + 1 < M by omega,
              ↓reduceDIte, QueryDecisionTree.eval_leaf,
              show (⟨t'.val + 1, by omega⟩ : Fin M) = t from Fin.ext ht'])
        (by simp only [pw, mod3PortWeight, Equiv.symm_apply_apply, ht', t.isLt, ↓reduceIte,
              QueryDecisionTree.eval_map, mod3PrefixSum_eval_queryEdgeAssign, neg_neg])
    · simp only [activeWeight, pt, mod3PortTarget, Equiv.symm_apply_apply, ht, ↓reduceDIte,
        QueryDecisionTree.eval_leaf, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  have hact2 : activeWeight (finProdFinEquiv (v, t)) 2 =
      if t.val + 1 < M then χ v - mod3PrefixSum ends v (t.val + 1) x else 0 := by
    by_cases ht : t.val + 1 < M
    · let t' : Fin M := ⟨t.val + 1, ht⟩
      have hpos : 0 < t'.val := by
        dsimp [t']
        omega
      rw [ite_eq_left ht]
      exact hact_of (u' := finProdFinEquiv (v, t')) (j' := 1)
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, ht, ↓reduceDIte,
              QueryDecisionTree.eval_leaf, t'])
        (by simp only [pw, mod3PortWeight, Equiv.symm_apply_apply, ht, ↓reduceIte,
              QueryDecisionTree.eval_map, mod3PrefixSum_eval_queryEdgeAssign])
        (by simp)
        (by simp only [pt, mod3PortTarget, Equiv.symm_apply_apply, hpos, ↓reduceDIte,
              QueryDecisionTree.eval_leaf, t', Nat.add_sub_cancel, Fin.eta])
        (by simp only [pw, mod3PortWeight, Equiv.symm_apply_apply, hpos, ↓reduceIte,
              QueryDecisionTree.eval_map, mod3PrefixSum_eval_queryEdgeAssign, t'])
    · simp only [activeWeight, pt, mod3PortTarget, Equiv.symm_apply_apply, ht, ↓reduceDIte,
        QueryDecisionTree.eval_leaf, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  have hdiv3 : activeWeight (finProdFinEquiv (v, t)) 0 + activeWeight (finProdFinEquiv (v, t)) 1 +
      activeWeight (finProdFinEquiv (v, t)) 2 ≠
      (if finProdFinEquiv (v, t) = ⟨0, hnum_pos⟩ then (1 : ZMod 3) else 0) := by
    simpa only [Fin.sum_univ_three, activeWeight] using hdiv
  rw [hact0, hact1, hact2] at hdiv3
  have hne_prefixM : mod3PrefixSum ends v M x ≠ χ v := by
    intro heq
    have hsucc := mod3PrefixSum_succ ends v t.val x
    have h1 : (if 0 < t.val then -(χ v - mod3PrefixSum ends v t.val x) else 0) =
        mod3PrefixSum ends v t.val x - (if 0 < t.val then χ v else 0) := by
      split_ifs with ht0
      · ring
      · rw [show t.val = 0 by omega]
        simp [mod3PrefixSum]
    have h2 : (if t.val + 1 < M then χ v - mod3PrefixSum ends v (t.val + 1) x else 0) =
        χ v - mod3PrefixSum ends v (t.val + 1) x := by
      split_ifs with htm <;> [rfl; rw [show t.val + 1 = M by omega, heq, sub_self]]
    have h0 : (if finProdFinEquiv (v, t) = ⟨0, hnum_pos⟩ then (1 : ZMod 3) else 0) =
        if 0 < t.val then 0 else χ v := by
      have h0e : (⟨0, hnum_pos⟩ : Fin (n * M)) = finProdFinEquiv (⟨0, by omega⟩, ⟨0, hM_pos⟩) :=
        Fin.ext (by simp [finProdFinEquiv])
      by_cases ht0 : 0 < t.val
      · rw [ite_eq_left ht0, ite_eq_right]
        intro h
        rw [h0e, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq] at h
        have := congrArg Fin.val h.2
        dsimp at this
        omega
      · rw [ite_eq_right ht0]
        have ht_eq : t = ⟨0, hM_pos⟩ := Fin.ext (show t.val = 0 by omega)
        simp only [χ, h0e, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, ht_eq, and_true]
    rw [h1, h2, h0] at hdiv3
    exact hdiv3 (by split_ifs <;> linear_combination -hsucc)
  have hne_sum : ∑ ed ∈ Multigraph.incidence ends v, modQIncSign 3 ends v ed *
      (if x (ed, 0) then (1 : ZMod 3) else if x (ed, 1) then 2 else 0) ≠ χ v := by
    have hM_eq : mod3PrefixSum ends v M x = ∑ ed ∈ Multigraph.incidence ends v,
        modQIncSign 3 ends v ed *
          (if x (ed, 0) then (1 : ZMod 3) else if x (ed, 1) then 2 else 0) := by
      dsimp only [mod3PrefixSum, mod3DecodeBits]
      rw [List.take_of_length_le ((hinc_len v).trans (le_max_right 1 k)),
        ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rwa [← hM_eq]
  obtain ⟨c₀, hc₀_mem, hc₀_loc, hc₀_eval⟩ :=
    CNF.exists_local_falsified_clause_mod3TseitinFormula x v hne_sum
  dsimp only [mod3Decode]
  rw [Equiv.symm_apply_apply, QueryDecisionTree.eval_map]
  set xL := (queryEdgeAssign (Multigraph.incidence ends v).toList (fun _ => false)).eval x
  have hloc (c : Clause (Fin m × Fin 2))
      (hc : ∀ ed j pol, ((ed, j), pol) ∈ c → ed ∈ Multigraph.incidence ends v) :
      c.eval xL = c.eval x :=
    clause_eval_eq_of_eq_on fun ⟨⟨ed, j⟩, pol⟩ hl => by
      simp [xL, eval_queryEdgeAssign, hc ed j pol hl]
  let pred (c : Clause (Fin m × Fin 2)) : Bool :=
    c.all (fun ⟨⟨ed, _⟩, _⟩ => decide (ed ∈ Multigraph.incidence ends v)) && !c.eval xL
  cases hf : (CNF.mod3TseitinFormula ends χ).find? pred with
  | none =>
    have hpred_c₀ : pred c₀ = true := by
      simp only [pred, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨fun ⟨⟨ed, j⟩, pol⟩ hl => hc₀_loc ed j pol hl, (hloc c₀ hc₀_loc).trans hc₀_eval⟩
    exact absurd hpred_c₀ (by simp [List.find?_eq_none.mp hf c₀ hc₀_mem])
  | some c =>
    have hc_pred := List.find?_some hf
    simp only [pred, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hc_pred
    exact ⟨List.mem_of_find?_eq_some hf,
      (hloc c fun ed j pol hl => hc_pred.1 ⟨⟨ed, j⟩, pol⟩ hl).symm.trans hc_pred.2⟩

end Mod3Separation

end Cslib.Complexity
