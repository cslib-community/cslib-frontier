/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
public import CslibFrontier.Computability.Pebbling.Pyramid
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# `∨₂`-Substituted Pebbling Contradictions (`Peb_G[∨₂]` and `Peb_{Π_h}[∨₂]`)

This module formalizes the `∨₂`-substituted pebbling contradictions `orPebblingCNF` on arbitrary
finite DAGs and specializes them to Cook's height-`h` pyramid `Π_h` (`pyramidOrPebblingCNF h`),
establishing an unconditional exponential separation between tree-like Resolution (and DPLL search
trees) and linear-size, constant-width general (DAG-like) Resolution
[BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015].

## Relation to existing `CslibFrontier` Resolution pebbling modules

`CslibFrontier` already formalizes `⊕₂`-substituted pebbling contradictions (`xorPebbling`,
`exists_refutation_xorPebbling`) in `CslibFrontier.Logics.Propositional.Resolution.PebblingSpace`.
This module complements those results with the `∨₂`-substituted family `Peb_G[∨₂]`, which:
- achieves clause width `≤ 4` (vs. `6` for `⊕₂`),
- proves the sharper black-pebbling lower bound `2 ^ (blackPebblingPrice G sink) ≤ d.size + 1`
  for arbitrary DAGs `G` (specializing to `2 ^ (h + 2) ≤ d.size + 1` on `Π_h` via Cook's theorem
  `blackPebblingPrice_pyramid_top` [Cook1974]),
- uses a computable `List`-based encoding (`orPebblingCNF`) directly evaluable on concrete DAGs,
  with `pyramidOrVarEquiv` derived from `Cslib.Pebbling.PyramidVertex.equivFin`.

## Main definitions

- `Cslib.Logic.PL.CNF.PyramidOrPebbling.orVal`: the `∨₂` gadget evaluation of a vertex under a
  Boolean assignment on `V × Bool`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.orFan`, `vertexOrClauses`, `sinkOrClauses`,
  `orPebblingCNF`: the `∨₂`-substituted pebbling contradiction for a vertex list `verts`,
  predecessor map `preds`, and target sink `sink`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.IsTopoOrdered`: predicate asserting that every predecessor
  of a vertex in `verts` appears strictly earlier in `verts`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.pyramidOrPebblingCNF`: the `∨₂`-substituted pebbling 4-CNF
  on Cook's height-`h` pyramid `Π_h`, using `Cslib.Pebbling.PyramidVertex.vertices` and
  `Cslib.Pebbling.PyramidVertex.preds`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.pyramidOrVarEquiv`, `pyramidOrPebblingCNFFin`: explicit
  computable bijection `PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2))` and the resulting
  `Fin`-indexed 4-CNF.

## Main results

- `orPebblingCNF_length`, `width_le_of_mem_orPebblingCNF`, `eval_orPebblingCNF_eq_true_iff`,
  `not_satisfiable_orPebblingCNF_of_topo`, `not_satisfiable_orPebblingCNF`,
  `mem_vars_orPebblingCNF_iff`, `card_vars_orPebblingCNF`: exact clause count, width bound
  `≤ d + 2`, semantics, unsatisfiability, and exact variable count `2 * verts.length` for general
  DAGs.
- `exists_refutation_orPebblingCNF`, `refutableInSize_orPebblingCNF`,
  `refutableInWidth_orPebblingCNF`, `refutableInSize_orPebblingCNF_of_wellFounded`,
  `refutableInWidth_orPebblingCNF_of_wellFounded`: linear-size, constant-width general Resolution
  refutations on topologically ordered or well-founded bounded-indegree DAGs.
- `blackPebblable_of_findsFalsifiedClause_orPebblingCNF`,
  `blackPebblingPrice_le_rank_add_one_orPebblingCNF`,
  `blackPebblingPrice_le_strahler_add_one_orPebblingCNF`,
  `two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF`,
  `two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF`: Ehrenfeucht–Haussler rank
  and Horton–Strahler simulation of the black pebbling game, yielding exponential tree-like
  Resolution and DPLL lower bounds in the black pebbling price of `sink`
  [BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004].
- `pyramidOrPebblingCNF_length`, `width_le_four_pyramidOrPebblingCNF`,
  `not_satisfiable_pyramidOrPebblingCNF`, `card_vars_pyramidOrPebblingCNF`,
  `exists_refutation_pyramidOrPebblingCNF`, `refutableInSize_pyramidOrPebblingCNF`,
  `refutableInWidth_pyramidOrPebblingCNF`, `two_pow_le_size_add_one_pyramidOrPebblingCNF`,
  `two_pow_le_leafCount_pyramidOrPebblingCNF`: specialization to Cook's pyramid `Π_h` [Cook1974].
- `pyramid_or_pebbling_tree_vs_general_resolution_separation`,
  `pyramidOrPebblingCNFFin_separation`, `pyramidOrPebblingCNFFin_superpolynomial_separation`:
  unconditional `O(N)` width-`4` general Resolution versus `2 ^ Ω(√N)` tree-like Resolution and
  DPLL separations on `Fin ((h + 1) * (h + 2))`
  [BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015].

## References

- [BonetEstebanGalesiJohannsen2000] María Luisa Bonet, Juan Luis Esteban, Nicola Galesi, and
  Jan Johannsen, *On the Relative Complexity of Resolution Refinements and Cutting Planes Proof
  Systems*, SIAM Journal on Computing 30(5), 2000, pp. 1462–1484.
- [BenSassonImpagliazzoWigderson2004] Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson,
  *Near Optimal Separation of Tree-like and General Resolution*, Combinatorica 24(4), 2004,
  pp. 585–603.
- [Cook1974] Stephen A. Cook, *An Observation on Time-Storage Trade Off*, Journal of Computer
  and System Sciences 9(3), 1974, pp. 308–316.
- [Nordstrom2015] Jakob Nordström, *On the Interplay Between Proof Complexity and SAT Solving*,
  ACM SIGLOG News 2(3), 2015, pp. 19–44.
-/

public section

namespace Cslib.Logic.PL.CNF.PyramidOrPebbling

open Cslib Cslib.Logic.PL Cslib.Pebbling

section CanonicalDefs

/-- The `∨₂` gadget value of a vertex `v` under an assignment `σ : V × Bool → Bool`. -/
@[expose] def orVal {V : Type*} (σ : V × Bool → Bool) (v : V) : Bool :=
  σ (v, false) || σ (v, true)

/-- Expand the conjunction `⋀_{b : us → Bool} (⋁_{u ∈ us} ¬(u, b u) ∨ acc)` into a CNF. -/
@[expose] def orFan {V : Type*} :
    List V → Cslib.Logic.PL.Clause (V × Bool) → Cslib.Logic.PL.CNF (V × Bool)
  | [], acc => [acc]
  | u :: us, acc =>
      orFan us (((u, false), false) :: acc) ++ orFan us (((u, true), false) :: acc)

/-- The `2 ^ (preds v).length` pebbling clauses encoding `(⋀_{u ∈ preds v} orVal u) → orVal v`. -/
@[expose] def vertexOrClauses {V : Type*} (preds : V → List V) (v : V) :
    Cslib.Logic.PL.CNF (V × Bool) :=
  orFan (preds v) [((v, false), true), ((v, true), true)]

/-- The two unit sink clauses encoding `¬ orVal sink`. -/
@[expose] def sinkOrClauses {V : Type*} (sink : V) : Cslib.Logic.PL.CNF (V × Bool) :=
  [[((sink, false), false)], [((sink, true), false)]]

/-- The `∨₂`-substituted pebbling contradiction for a vertex list `verts`, predecessor lists
`preds`, and target sink `sink`. -/
@[expose] def orPebblingCNF {V : Type*} (verts : List V) (preds : V → List V) (sink : V) :
    Cslib.Logic.PL.CNF (V × Bool) :=
  verts.flatMap (vertexOrClauses preds) ++ sinkOrClauses sink

/-- The `∨₂`-substituted pebbling contradiction on Cook's pyramid `Π_h`. -/
@[expose] def pyramidOrPebblingCNF (h : ℕ) :
    Cslib.Logic.PL.CNF (Cslib.Pebbling.PyramidVertex h × Bool) :=
  orPebblingCNF (Cslib.Pebbling.PyramidVertex.vertices h)
    (Cslib.Pebbling.PyramidVertex.preds h) (Cslib.Pebbling.PyramidVertex.top h)

end CanonicalDefs

/-! ### Clause Counts -/

/-- `orFan us acc` produces exactly `2 ^ us.length` clauses. -/
private theorem orFan_length {V : Type*} (us : List V) (acc : Clause (V × Bool)) :
    (orFan us acc).length = 2 ^ us.length := by
  induction us generalizing acc with
  | nil => simp [orFan]
  | cons u us ih =>
    simp [orFan, ih, pow_succ, mul_two]

/-- `vertexOrClauses preds v` produces exactly `2 ^ (preds v).length` clauses. -/
private theorem vertexOrClauses_length {V : Type*} (preds : V → List V) (v : V) :
    (vertexOrClauses preds v).length = 2 ^ (preds v).length := by
  simpa [vertexOrClauses] using orFan_length (preds v) [((v, false), true), ((v, true), true)]

/-- Exact clause count of `orPebblingCNF verts preds sink`. -/
theorem orPebblingCNF_length {V : Type*} (verts : List V) (preds : V → List V) (sink : V) :
    (orPebblingCNF verts preds sink).length =
      (verts.map (fun v => 2 ^ (preds v).length)).sum + 2 := by
  simp [orPebblingCNF, sinkOrClauses, List.length_flatMap, vertexOrClauses_length]

/-! ### Clause Lengths and Width Bounds -/

/-- Every clause in `orFan us acc` has length `us.length + acc.length`. -/
private theorem length_eq_of_mem_orFan {V : Type*} (us : List V) (acc : Clause (V × Bool))
    {c : Clause (V × Bool)} (hc : c ∈ orFan us acc) :
    c.length = us.length + acc.length := by
  induction us generalizing acc with
  | nil =>
    simp only [orFan, List.mem_singleton] at hc
    subst hc
    simp
  | cons u us ih =>
    simp only [orFan, List.mem_append] at hc
    rcases hc with hc | hc
    · have h := ih (((u, false), false) :: acc) hc
      simp only [List.length_cons] at h ⊢
      omega
    · have h := ih (((u, true), false) :: acc) hc
      simp only [List.length_cons] at h ⊢
      omega

/-- Every clause in `vertexOrClauses preds v` has length `(preds v).length + 2`. -/
private theorem length_eq_of_mem_vertexOrClauses {V : Type*} (preds : V → List V) (v : V)
    {c : Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) :
    c.length = (preds v).length + 2 := by
  simpa [vertexOrClauses] using
    length_eq_of_mem_orFan (preds v) [((v, false), true), ((v, true), true)] hc

/-- Every clause in `orPebblingCNF verts preds sink` has width at most `d + 2` whenever every
listed vertex has at most `d` predecessors. -/
theorem width_le_of_mem_orPebblingCNF {V : Type*} [DecidableEq V]
    {verts : List V} {preds : V → List V} {sink : V} {d : ℕ}
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d)
    {c : Clause (V × Bool)} (hc : c ∈ orPebblingCNF verts preds sink) :
    c.width ≤ d + 2 := by
  have hle : c.width ≤ c.length := List.toFinset_card_le c
  simp only [orPebblingCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨v, hv, hcv⟩ | hcs
  · have hlen := length_eq_of_mem_vertexOrClauses preds v hcv
    have hdv := hdeg v hv
    omega
  · simp only [sinkOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl
    · have hlen : ([((sink, false), false)] : Clause (V × Bool)).length = 1 := rfl
      omega
    · have hlen : ([((sink, true), false)] : Clause (V × Bool)).length = 1 := rfl
      omega

/-! ### Semantics and Unsatisfiability -/

/-- Exact evaluation semantics of `orFan us acc`. -/
private theorem eval_orFan_eq_true_iff {V : Type*} (σ : V × Bool → Bool) :
    ∀ (us : List V) (acc : Clause (V × Bool)),
      CNF.eval σ (orFan us acc) = true ↔
        ((∀ u ∈ us, orVal σ u = true) → Clause.eval σ acc = true) := by
  intro us
  induction us with
  | nil =>
    intro acc
    simp [orFan]
  | cons u us ih =>
    intro acc
    rw [orFan, CNF.eval_append, Bool.and_eq_true, ih, ih]
    constructor
    · intro ⟨hf, ht⟩ hall
      have hus : ∀ x ∈ us, orVal σ x = true := fun x hx => hall x (List.mem_cons_of_mem u hx)
      have hu : orVal σ u = true := hall u List.mem_cons_self
      have h1 := hf hus
      have h2 := ht hus
      simp only [Clause.eval_eq_true_iff, List.mem_cons, exists_eq_or_imp] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · simp [orVal, h1, h2] at hu
        · exact (Clause.eval_eq_true_iff σ acc).2 h2
      · exact (Clause.eval_eq_true_iff σ acc).2 h1
    · intro h
      have hbranch : ∀ b : Bool, (∀ x ∈ us, orVal σ x = true) →
          Clause.eval σ (((u, b), false) :: acc) = true := fun b hus => by
        by_cases hub : σ (u, b) = false
        · exact (Clause.eval_eq_true_iff σ _).2 ⟨((u, b), false), List.mem_cons_self, hub⟩
        · have hub' : σ (u, b) = true := Bool.eq_true_of_not_eq_false hub
          have hall : ∀ x ∈ u :: us, orVal σ x = true := fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx'
            · cases b <;> simp [orVal, hub']
            · exact hus x hx'
          rcases (Clause.eval_eq_true_iff σ acc).1 (h hall) with ⟨l, hl, hleval⟩
          exact (Clause.eval_eq_true_iff σ _).2 ⟨l, List.mem_cons_of_mem _ hl, hleval⟩
      exact ⟨hbranch false, hbranch true⟩

/-- Exact evaluation semantics of `vertexOrClauses preds v`. -/
private theorem eval_vertexOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (preds : V → List V) (v : V) :
    CNF.eval σ (vertexOrClauses preds v) = true ↔
      ((∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) := by
  rw [vertexOrClauses, eval_orFan_eq_true_iff]
  have hacc : Clause.eval σ [((v, false), true), ((v, true), true)] = true ↔ orVal σ v = true := by
    simp [orVal]
  rw [hacc]

/-- Exact evaluation semantics of `sinkOrClauses sink`. -/
private theorem eval_sinkOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool) (sink : V) :
    CNF.eval σ (sinkOrClauses sink) = true ↔ orVal σ sink = false := by
  simp [sinkOrClauses, orVal]

/-- Exact evaluation semantics of `orPebblingCNF verts preds sink`. -/
theorem eval_orPebblingCNF_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (verts : List V) (preds : V → List V) (sink : V) :
    CNF.eval σ (orPebblingCNF verts preds sink) = true ↔
      (∀ v ∈ verts, (∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) ∧
        orVal σ sink = false := by
  rw [orPebblingCNF, CNF.eval_append, Bool.and_eq_true, eval_sinkOrClauses_eq_true_iff]
  constructor
  · intro ⟨hverts, hsink⟩
    refine ⟨?_, hsink⟩
    intro v hv
    rw [← eval_vertexOrClauses_eq_true_iff]
    rw [CNF.eval_eq_true_iff] at hverts ⊢
    intro c hc
    exact hverts c (List.mem_flatMap.2 ⟨v, hv, hc⟩)
  · intro ⟨hverts, hsink⟩
    refine ⟨?_, hsink⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_flatMap.1 hc with ⟨v, hv, hcv⟩
    have hvtrue : CNF.eval σ (vertexOrClauses preds v) = true :=
      (eval_vertexOrClauses_eq_true_iff σ preds v).2 (hverts v hv)
    exact (CNF.eval_eq_true_iff σ _).1 hvtrue c hcv

/-- A vertex list `verts` is topologically ordered for `preds` if every predecessor of a vertex
in `verts` appears strictly earlier in `verts`. -/
@[expose] def IsTopoOrdered {V : Type*} (verts : List V) (preds : V → List V) : Prop :=
  ∀ l₁ v l₂, verts = l₁ ++ v :: l₂ → ∀ u ∈ preds v, u ∈ l₁

/-- Any `orPebblingCNF` on a topologically ordered vertex list containing `sink` is
unsatisfiable. -/
theorem not_satisfiable_orPebblingCNF_of_topo {V : Type*}
    {verts : List V} {preds : V → List V} {sink : V}
    (htopo : IsTopoOrdered verts preds) (hsink : sink ∈ verts) :
    ¬ (orPebblingCNF verts preds sink).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hverts, hsfalse⟩ := (eval_orPebblingCNF_eq_true_iff σ verts preds sink).1 hσ
  have hall : ∀ l₁ l₂, verts = l₁ ++ l₂ → ∀ v ∈ l₁, orVal σ v = true := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil =>
      intro _ _ v hv
      cases hv
    | append_singleton l₁ w ih =>
      intro l₂ hsplit v hv
      have hsplit' : verts = l₁ ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
      have hprev : ∀ u ∈ l₁, orVal σ u = true := ih (w :: l₂) hsplit'
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hprev v hv
      · have hv_mem : v ∈ verts := by
          rw [hsplit']
          simp
        exact hverts v hv_mem (fun u hu => hprev u (htopo l₁ v l₂ hsplit' u hu))
  have hs_true : orVal σ sink = true := hall verts [] (by simp) sink hsink
  simp [hs_true] at hsfalse

/-- Any `orPebblingCNF` on a well-founded digraph whose vertex list `verts` is closed under
`preds`, contains `sink`, and has `preds` sound for `G.Adj` is unsatisfiable. -/
theorem not_satisfiable_orPebblingCNF {V : Type*} {G : Digraph V}
    (hwf : WellFounded G.Adj) {verts : List V} {preds : V → List V} {sink : V}
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts)
    (hpreds : ∀ u v, u ∈ preds v → G.Adj u v) :
    ¬ (orPebblingCNF verts preds sink).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hverts, hsfalse⟩ := (eval_orPebblingCNF_eq_true_iff σ verts preds sink).1 hσ
  have hall : ∀ v : V, v ∈ verts → orVal σ v = true := by
    intro v
    refine hwf.induction (C := fun x => x ∈ verts → orVal σ x = true) v ?_
    intro w ih hw
    exact hverts w hw (fun u hu => ih u (hpreds u w hu) (hclosed w hw u hu))
  have hs_true : orVal σ sink = true := hall sink hsink
  simp [hs_true] at hsfalse

/-! ### Cook's Pyramid `Π_h`: Predecessors, Vertex Enumeration, Clause Count, Width, and Unsat -/

/-- Every vertex of `Π_h` has at most `2` predecessors in `PyramidVertex.preds h`. -/
private theorem length_pyramidPreds_le_two (h : ℕ) (v : PyramidVertex h) :
    (PyramidVertex.preds h v).length ≤ 2 := by
  rw [PyramidVertex.length_preds]
  split_ifs <;> omega

/-- The level-`l` row inside `PyramidVertex.vertices h` is strictly ordered by level, so
`PyramidVertex.vertices h` is topologically ordered for `PyramidVertex.preds h`. -/
theorem isTopoOrdered_pyramidVertices (h : ℕ) :
    IsTopoOrdered (PyramidVertex.vertices h) (PyramidVertex.preds h) := by
  intro l₁ v l₂ hsplit u hu
  have hadj : (pyramid h).Adj u v := (PyramidVertex.mem_preds_iff_adj h u v).1 hu
  have hlt : u.level < v.level := by
    have h1 := (pyramid_adj.1 hadj).1
    omega
  have hmono :
      ∀ (i j : ℕ) (hi : i < (PyramidVertex.vertices h).length)
        (hj : j < (PyramidVertex.vertices h).length),
        i ≤ j → (PyramidVertex.vertices h)[i].level ≤ (PyramidVertex.vertices h)[j].level := by
    have hpair :
        List.Pairwise (fun a b : PyramidVertex h => a.level ≤ b.level)
          (PyramidVertex.vertices h) := by
      unfold PyramidVertex.vertices
      rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro l _
        rw [List.pairwise_map]
        exact List.pairwise_iff_getElem.2 (fun _ _ _ _ _ => Nat.le_refl l)
      · refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := h + 1))
        intro l₁ l₂ hl a ha b hb
        rw [List.mem_map] at ha hb
        rcases ha with ⟨_, _, rfl⟩
        rcases hb with ⟨_, _, rfl⟩
        exact Nat.le_of_lt hl
    exact fun i j hi hj hij => by
      rcases lt_or_eq_of_le hij with hlt' | rfl
      · exact List.pairwise_iff_getElem.1 hpair i j hi hj hlt'
      · exact Nat.le_refl _
  have hu_mem : u ∈ PyramidVertex.vertices h := PyramidVertex.mem_vertices h u
  rw [hsplit, List.mem_append, List.mem_cons] at hu_mem
  rcases hu_mem with hu_l₁ | rfl | hu_l₂
  · exact hu_l₁
  · omega
  · rcases List.mem_iff_getElem.1 hu_l₂ with ⟨k, hk, hget⟩
    have hv_idx : l₁.length < (PyramidVertex.vertices h).length := by
      rw [hsplit]
      simp
    have hu_idx : l₁.length + 1 + k < (PyramidVertex.vertices h).length := by
      rw [hsplit]
      simp
      omega
    have hle := hmono l₁.length (l₁.length + 1 + k) hv_idx hu_idx (by omega)
    have hget_v : (PyramidVertex.vertices h)[l₁.length]'hv_idx = v := by
      simp [hsplit]
    have hget_u : (PyramidVertex.vertices h)[l₁.length + 1 + k]'hu_idx = u := by
      have : (l₁ ++ v :: l₂)[l₁.length + 1 + k]'(by simpa [hsplit] using hu_idx) = l₂[k]'hk := by
        rw [List.getElem_append_right (by omega)]
        have heq : l₁.length + 1 + k - l₁.length = k + 1 := by omega
        simp [heq]
      simpa [hsplit, hget] using this
    rw [hget_v, hget_u] at hle
    omega

/-- Helper arithmetic identity for the pyramid clause sum over levels `0 .. h`. -/
private theorem sum_range_pyramid_clauses (h : ℕ) :
    ((List.range (h + 1)).map (fun k => (h + 1 - k) * (if k = 0 then 1 else 4))).sum =
      2 * h ^ 2 + 3 * h + 1 := by
  have htail : ∀ n : ℕ, ((List.range n).map (fun j => 4 * (j + 1))).sum = 2 * n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      ring
  have hsplit : List.range (h + 1) = 0 :: (List.range h).map Nat.succ := by
    rw [List.range_succ_eq_map]
  rw [hsplit, List.map_cons, List.sum_cons, List.map_map]
  have hzero : (h + 1 - 0) * (if (0 : ℕ) = 0 then 1 else 4) = h + 1 := by simp
  rw [hzero]
  have hrev :
      ((List.range h).map ((fun k => (h + 1 - k) * (if k = 0 then 1 else 4)) ∘ Nat.succ)).sum =
        ((List.range h).map (fun j => 4 * (j + 1))).sum := by
    have hmap :
        (List.range h).map ((fun k => (h + 1 - k) * (if k = 0 then 1 else 4)) ∘ Nat.succ) =
          ((List.range h).map (fun j => 4 * (j + 1))).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range,
          List.getElem_range, Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte]
        have : h + 1 - (i + 1) = h - 1 - i + 1 := by omega
        rw [this, mul_comm]
    rw [hmap, List.sum_reverse]
  rw [hrev, htail]
  ring

/-- Exact clause count of `pyramidOrPebblingCNF h`: `2 * h ^ 2 + 3 * h + 3`. -/
theorem pyramidOrPebblingCNF_length (h : ℕ) :
    (pyramidOrPebblingCNF h).length = 2 * h ^ 2 + 3 * h + 3 := by
  rw [pyramidOrPebblingCNF, orPebblingCNF_length]
  have hsum :
      ((PyramidVertex.vertices h).map (fun v => 2 ^ (PyramidVertex.preds h v).length)).sum =
        ((List.range (h + 1)).map (fun l => (h + 1 - l) * (if l = 0 then 1 else 4))).sum := by
    unfold PyramidVertex.vertices
    rw [List.sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro l _
    have hconst :
        ((List.range (h + 1 - l)).attach.map fun ⟨p, hp⟩ =>
          (⟨l, p, by
            have hlt : p < h + 1 - l := List.mem_range.mp hp
            omega⟩ : PyramidVertex h)).map (fun v => 2 ^ (PyramidVertex.preds h v).length) =
          List.replicate (h + 1 - l) (if l = 0 then 1 else 4) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.getElem_map, List.getElem_replicate]
        rw [PyramidVertex.length_preds]
        split_ifs <;> norm_num
    rw [hconst, List.sum_replicate, smul_eq_mul]
  rw [hsum, sum_range_pyramid_clauses]

/-- Every clause of `pyramidOrPebblingCNF h` has width at most `4`. -/
theorem width_le_four_pyramidOrPebblingCNF (h : ℕ)
    {c : Clause (PyramidVertex h × Bool)} (hc : c ∈ pyramidOrPebblingCNF h) :
    c.width ≤ 4 :=
  width_le_of_mem_orPebblingCNF (d := 2) (fun v _ => length_pyramidPreds_le_two h v) hc

/-- `pyramidOrPebblingCNF h` is unsatisfiable for every `h : ℕ`. -/
theorem not_satisfiable_pyramidOrPebblingCNF (h : ℕ) :
    ¬ (pyramidOrPebblingCNF h).Satisfiable :=
  not_satisfiable_orPebblingCNF_of_topo (isTopoOrdered_pyramidVertices h)
    (PyramidVertex.mem_vertices h (PyramidVertex.top h))

/-! ### Literal Membership and Exact Variable Counts -/

/-- Structural characterization of literals in any clause `c ∈ orFan us acc`:
every literal of `acc` belongs to `c`, every `u ∈ us` contributes a negative literal
`((u, b), false)` for some `b : Bool`, and no other literals occur in `c`. -/
private theorem mem_orFan_literals {V : Type*} (us : List V) (acc : Clause (V × Bool))
    {c : Clause (V × Bool)} (hc : c ∈ orFan us acc) :
    (∀ l ∈ acc, l ∈ c) ∧
    (∀ u ∈ us, ∃ b : Bool, ((u, b), false) ∈ c) ∧
    (∀ l ∈ c, l ∈ acc ∨ ∃ u ∈ us, ∃ b : Bool, l = ((u, b), false)) := by
  induction us generalizing acc with
  | nil =>
    simp only [orFan, List.mem_singleton] at hc
    subst hc
    exact ⟨fun _ hl => hl, fun _ hu => (List.not_mem_nil hu).elim, fun _ hl => Or.inl hl⟩
  | cons u us ih =>
    simp only [orFan, List.mem_append] at hc
    have hstep : ∀ b : Bool, c ∈ orFan us (((u, b), false) :: acc) →
        (∀ l ∈ acc, l ∈ c) ∧
        (∀ w ∈ u :: us, ∃ b', ((w, b'), false) ∈ c) ∧
        (∀ l ∈ c, l ∈ acc ∨ ∃ w ∈ u :: us, ∃ b', l = ((w, b'), false)) := fun b hc => by
      obtain ⟨hacc, hus, hall⟩ := ih (((u, b), false) :: acc) hc
      refine ⟨fun l hl => hacc l (List.mem_cons_of_mem _ hl), fun w hw => ?_, fun l hl => ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw'
        · exact ⟨b, hacc _ List.mem_cons_self⟩
        · exact hus w hw'
      · rcases hall l hl with hl' | ⟨w, hw, b', rfl⟩
        · rcases List.mem_cons.1 hl' with rfl | hl''
          · exact Or.inr ⟨u, List.mem_cons_self, b, rfl⟩
          · exact Or.inl hl''
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, b', rfl⟩
    rcases hc with hc | hc
    · exact hstep false hc
    · exact hstep true hc

/-- `orFan us acc` is always nonempty. -/
private theorem orFan_nonempty {V : Type*} (us : List V) (acc : Clause (V × Bool)) :
    ∃ c, c ∈ orFan us acc := by
  have hpos : 0 < (orFan us acc).length := by
    rw [orFan_length]
    exact Nat.two_pow_pos _
  exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)

/-- When `verts` is closed under `preds` and contains `sink`, the variables occurring in
`orPebblingCNF verts preds sink` are precisely `verts × Bool`. -/
theorem mem_vars_orPebblingCNF_iff {V : Type*}
    {verts : List V} {preds : V → List V} {sink : V}
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts)
    (x : V × Bool) :
    x ∈ (orPebblingCNF verts preds sink).vars ↔ x.1 ∈ verts := by
  rcases x with ⟨v, b⟩
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c, hc, pol, hmem⟩
    simp only [orPebblingCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨w, hw, hcw⟩ | hcs
    · obtain ⟨_, _, hall⟩ :=
        mem_orFan_literals (preds w) [((w, false), true), ((w, true), true)] hcw
      rcases hall ((v, b), pol) hmem with hacc | ⟨u, hu, b', heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hacc
        rcases hacc with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, _⟩, _⟩ <;> exact hw
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, _⟩, _⟩
        exact hclosed w hw v hu
    · simp only [sinkOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl
      · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨rfl, _⟩, _⟩
        exact hsink
      · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨rfl, _⟩, _⟩
        exact hsink
  · intro hv
    obtain ⟨c, hc⟩ := orFan_nonempty (preds v) [((v, false), true), ((v, true), true)]
    obtain ⟨hacc, _, _⟩ := mem_orFan_literals (preds v) [((v, false), true), ((v, true), true)] hc
    refine ⟨c, ?_, true, ?_⟩
    · simp only [orPebblingCNF, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨v, hv, hc⟩
    · cases b
      · exact hacc _ List.mem_cons_self
      · exact hacc _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Exact variable count of `orPebblingCNF verts preds sink` when `verts` has no duplicates,
is closed under `preds`, and contains `sink`. -/
theorem card_vars_orPebblingCNF {V : Type*} [DecidableEq V]
    {verts : List V} {preds : V → List V} {sink : V}
    (hnodup : verts.Nodup)
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts) :
    (orPebblingCNF verts preds sink).vars.toFinset.card = 2 * verts.length := by
  have heq :
      (orPebblingCNF verts preds sink).vars.toFinset =
        verts.toFinset ×ˢ (Finset.univ : Finset Bool) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_product, Finset.mem_univ, and_true]
    exact mem_vars_orPebblingCNF_iff hclosed hsink x
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    List.toFinset_card_of_nodup hnodup, mul_comm]

/-- `pyramidOrPebblingCNF h` has exactly `(h + 1) * (h + 2)` variables. -/
theorem card_vars_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).vars.toFinset.card = (h + 1) * (h + 2) := by
  rw [pyramidOrPebblingCNF,
    card_vars_orPebblingCNF (PyramidVertex.nodup_vertices h)
      (fun _ _ u _ => PyramidVertex.mem_vertices h u) (PyramidVertex.mem_vertices h _),
    PyramidVertex.length_vertices]
  have heven : Even ((h + 1) * (h + 2)) := by
    simpa [Nat.add_assoc] using Nat.even_mul_succ_self (h + 1)
  rcases heven with ⟨k, hk⟩
  omega

section GeneralUpper

variable {V : Type*} [DecidableEq V]

private theorem width_cons_le (x : Literal (V × Bool)) (acc : Clause (V × Bool)) :
    Clause.width (x :: acc) ≤ acc.width + 1 := by
  apply Clause.width_le_width_add_one (x := x)
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hmem
  · exact Or.inr rfl
  · exact Or.inl hmem

private theorem width_pair_le_two (x y : Literal (V × Bool)) :
    Clause.width [x, y] ≤ 2 := by
  simpa [Clause.width] using (List.toFinset_card_le [x, y])

private theorem width_singleton_le_one (x : Literal (V × Bool)) :
    Clause.width [x] ≤ 1 := by
  simp [Clause.width]

/-- Single-pivot resolution step: given `c₁ ⊆ (x, true) :: target` with `(x, true) ∈ c₁`
and `c₂ ⊆ (x, false) :: target`, append at most one resolution line of width `≤ target.width`
to derive a subclause of `target`. -/
private theorem resolve_or_keep {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    {c₁ c₂ target : Clause (V × Bool)} {x : V × Bool}
    (hproof : φ.IsProof ls)
    (hc₁_mem : c₁ ∈ ls) (hc₂_mem : c₂ ∈ ls)
    (hx_pos : (x, true) ∈ c₁)
    (hc₁_sub : ∀ l ∈ c₁, l ∈ target ∨ l = (x, true))
    (hc₂_sub : ∀ l ∈ c₂, l ∈ (x, false) :: target) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      (∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ target) ∧
      ls'.length ≤ 1 ∧
      (∀ c ∈ ls', c.width ≤ target.width) := by
  by_cases hx_neg : (x, false) ∈ c₂
  · let r : Clause (V × Bool) := c₁.resolvent c₂ x
    have hr_sub : ∀ l ∈ r, l ∈ target := by
      intro l hl
      rcases Clause.mem_resolvent.mp hl with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
      · rcases hc₁_sub l hl₁ with ht | rfl
        · exact ht
        · exact False.elim (hne rfl)
      · rcases List.mem_cons.mp (hc₂_sub l hl₂) with rfl | ht
        · exact False.elim (hne rfl)
        · exact ht
    refine ⟨[r], CNF.IsProof.resolvent x hproof hc₁_mem hc₂_mem hx_pos hx_neg,
      ⟨r, List.mem_cons_self, hr_sub⟩, le_rfl, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact Clause.width_le_width hr_sub
  · have hc₂_target : ∀ l ∈ c₂, l ∈ target := by
      intro l hl
      rcases List.mem_cons.mp (hc₂_sub l hl) with rfl | ht
      · exact False.elim (hx_neg hl)
      · exact ht
    exact ⟨[], hproof, ⟨c₂, hc₂_mem, hc₂_target⟩, Nat.zero_le 1, by simp⟩

/-- Eliminate a single unit negative clause `[(x, false)] ∈ φ` against `c₁ ⊆ (x, true) :: target`,
appending at most `2` lines of width `≤ max 1 target.width`. -/
private theorem elim_pos_literal_with_unit {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    {c₁ target : Clause (V × Bool)} {x : V × Bool}
    (hproof : φ.IsProof ls) (hc₁_mem : c₁ ∈ ls)
    (hunit : [(x, false)] ∈ φ)
    (hc₁_sub : ∀ l ∈ c₁, l ∈ target ∨ l = (x, true)) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      (∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ target) ∧
      ls'.length ≤ 2 ∧
      (∀ c ∈ ls', c.width ≤ max 1 target.width) := by
  by_cases hx_pos : (x, true) ∈ c₁
  · let u : Clause (V × Bool) := [(x, false)]
    have hproof_u : φ.IsProof (u :: ls) := CNF.IsProof.mem hproof hunit
    obtain ⟨ls₁, hproof₁, ⟨c, hc_mem, hc_sub⟩, hlen₁, hw₁⟩ :=
      resolve_or_keep hproof_u (List.mem_cons_of_mem u hc₁_mem) List.mem_cons_self hx_pos hc₁_sub
        (fun l hl => by
          simp only [u, List.mem_singleton] at hl
          subst hl
          exact List.mem_cons_self)
    refine ⟨ls₁ ++ [u], ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hproof₁
    · refine ⟨c, ?_, hc_sub⟩
      simpa only [List.append_assoc, List.singleton_append] using hc_mem
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro d hd
      rcases List.mem_append.mp hd with hd₁ | hdu
      · exact le_trans (hw₁ d hd₁) (le_max_right 1 target.width)
      · simp only [List.mem_singleton] at hdu
        subst hdu
        exact le_trans (width_singleton_le_one (x, false)) (le_max_left 1 target.width)
  · have hc₁_target : ∀ l ∈ c₁, l ∈ target := by
      intro l hl
      rcases hc₁_sub l hl with ht | rfl
      · exact ht
      · exact False.elim (hx_pos hl)
    exact ⟨[], hproof, ⟨c₁, hc₁_mem, hc₁_target⟩, Nat.zero_le 2, by simp⟩

/-- First half of an `orFan` elimination step: given a subclause `cu` of
`[((u, false), true), ((u, true), true)]` and an elimination step for the `false` branch, derive a
subclause `r₁` of `((u, true), true) :: acc`. -/
private theorem eliminate_orFan_fst_bit {φ : CNF (V × Bool)} {u : V} {us : List V}
    {acc cu : Clause (V × Bool)} {ls : List (Clause (V × Bool))}
    (hproof : φ.IsProof ls) (hcu_mem : cu ∈ ls)
    (hcu_sub : ∀ l ∈ cu, l = ((u, false), true) ∨ l = ((u, true), true))
    (hrec : ∃ ls₀ : List (Clause (V × Bool)),
      φ.IsProof (ls₀ ++ ls) ∧
      (∃ c₀ ∈ ls₀ ++ ls, ∀ l ∈ c₀, l ∈ ((u, false), false) :: acc) ∧
      ls₀.length ≤ 3 * 2 ^ us.length - 2 ∧
      (∀ c ∈ ls₀, c.width ≤ us.length + Clause.width (((u, false), false) :: acc))) :
    ∃ ls₁ : List (Clause (V × Bool)),
      φ.IsProof (ls₁ ++ ls) ∧
      (∃ r₁ ∈ ls₁ ++ ls, ∀ l ∈ r₁, l ∈ acc ∨ l = ((u, true), true)) ∧
      ls₁.length ≤ (3 * 2 ^ us.length - 2) + 1 ∧
      (∀ c ∈ ls₁, c.width ≤ (u :: us).length + acc.width) := by
  by_cases h0 : ((u, false), true) ∈ cu
  · obtain ⟨ls₀, hproof₀, ⟨c₀, hc₀_mem, hc₀_sub⟩, hlen₀, hw₀⟩ := hrec
    let target₁ : Clause (V × Bool) := ((u, true), true) :: acc
    have hcu_t : ∀ l ∈ cu, l ∈ target₁ ∨ l = ((u, false), true) := by
      intro l hl
      rcases hcu_sub l hl with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl List.mem_cons_self
    have hc₀_t : ∀ l ∈ c₀, l ∈ ((u, false), false) :: target₁ := by
      intro l hl
      rcases List.mem_cons.mp (hc₀_sub l hl) with rfl | hl_acc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl_acc)
    obtain ⟨ls_r, hproof_r, ⟨r₁, hr₁_mem, hr₁_sub⟩, hlen_r, hw_r⟩ :=
      resolve_or_keep hproof₀ (List.mem_append_right ls₀ hcu_mem) hc₀_mem h0 hcu_t hc₀_t
    refine ⟨ls_r ++ ls₀, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using hproof_r
    · refine ⟨r₁, by simpa only [List.append_assoc] using hr₁_mem, ?_⟩
      intro l hl
      rcases List.mem_cons.mp (hr₁_sub l hl) with rfl | hl_acc
      · exact Or.inr rfl
      · exact Or.inl hl_acc
    · simp only [List.length_append]
      omega
    · intro c hc
      rcases List.mem_append.mp hc with hcr | hc₀
      · have h1 : c.width ≤ Clause.width (((u, true), true) :: acc) := hw_r c hcr
        have h2 := width_cons_le ((u, true), true) acc
        simp only [List.length_cons]
        omega
      · have h1 := hw₀ c hc₀
        have h2 := width_cons_le ((u, false), false) acc
        simp only [List.length_cons]
        omega
  · refine ⟨[], hproof, ⟨cu, hcu_mem, ?_⟩, Nat.zero_le _, by simp⟩
    intro l hl
    rcases hcu_sub l hl with rfl | rfl
    · exact False.elim (h0 hl)
    · exact Or.inr rfl

/-- Second half of an `orFan` elimination step: given `r₁ ⊆ ((u, true), true) :: acc` and an
elimination step for the `true` branch, derive a subclause `r₂` of `acc`. -/
private theorem eliminate_orFan_snd_bit {φ : CNF (V × Bool)} {u : V} {us : List V}
    {acc r₁ : Clause (V × Bool)} {ls : List (Clause (V × Bool))}
    (hproof : φ.IsProof ls) (hr₁_mem : r₁ ∈ ls)
    (hr₁_sub : ∀ l ∈ r₁, l ∈ acc ∨ l = ((u, true), true))
    (hrec : ∃ ls_b : List (Clause (V × Bool)),
      φ.IsProof (ls_b ++ ls) ∧
      (∃ c₁ ∈ ls_b ++ ls, ∀ l ∈ c₁, l ∈ ((u, true), false) :: acc) ∧
      ls_b.length ≤ 3 * 2 ^ us.length - 2 ∧
      (∀ c ∈ ls_b, c.width ≤ us.length + Clause.width (((u, true), false) :: acc))) :
    ∃ ls₂ : List (Clause (V × Bool)),
      φ.IsProof (ls₂ ++ ls) ∧
      (∃ r₂ ∈ ls₂ ++ ls, ∀ l ∈ r₂, l ∈ acc) ∧
      ls₂.length ≤ (3 * 2 ^ us.length - 2) + 1 ∧
      (∀ c ∈ ls₂, c.width ≤ (u :: us).length + acc.width) := by
  by_cases h1 : ((u, true), true) ∈ r₁
  · obtain ⟨ls_b, hproof_b, ⟨c₁, hc₁_mem, hc₁_sub⟩, hlen_b, hw_b⟩ := hrec
    obtain ⟨ls_r, hproof_r, ⟨r₂, hr₂_mem, hr₂_sub⟩, hlen_r, hw_r⟩ :=
      resolve_or_keep hproof_b (List.mem_append_right ls_b hr₁_mem) hc₁_mem h1 hr₁_sub hc₁_sub
    refine ⟨ls_r ++ ls_b, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using hproof_r
    · exact ⟨r₂, by simpa only [List.append_assoc] using hr₂_mem, hr₂_sub⟩
    · simp only [List.length_append]
      omega
    · intro c hc
      rcases List.mem_append.mp hc with hcr | hcb
      · have hle := hw_r c hcr
        simp only [List.length_cons]
        omega
      · have hle := hw_b c hcb
        have hwa := width_cons_le ((u, true), false) acc
        simp only [List.length_cons]
        omega
  · refine ⟨[], hproof, ⟨r₁, hr₁_mem, ?_⟩, Nat.zero_le _, by simp⟩
    intro l hl
    rcases hr₁_sub l hl with hl_acc | rfl
    · exact hl_acc
    · exact False.elim (h1 hl)

/-- Inductive general Resolution elimination of `us` from `orFan us acc`.
Given an existing proof `ls` containing a subclause of `[((u, false), true), ((u, true), true)]`
for every `u ∈ us`, extends `ls` by at most `3 * 2 ^ us.length - 2` lines, each of width at most
`us.length + acc.width`, to derive a subclause of `acc`. -/
private theorem eliminate_orFan {φ : CNF (V × Bool)} :
    ∀ (us : List V) (acc : Clause (V × Bool)) (ls : List (Clause (V × Bool))),
      φ.IsProof ls →
      (∀ c ∈ orFan us acc, c ∈ φ) →
      (∀ u ∈ us, ∃ c ∈ ls, ∀ l ∈ c, l = ((u, false), true) ∨ l = ((u, true), true)) →
      ∃ ls' : List (Clause (V × Bool)),
        φ.IsProof (ls' ++ ls) ∧
        (∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ acc) ∧
        ls'.length ≤ 3 * 2 ^ us.length - 2 ∧
        (∀ c ∈ ls', c.width ≤ us.length + acc.width)
  | [], acc, ls, hproof, hfan, _ => by
      refine ⟨[acc], CNF.IsProof.mem hproof (hfan acc (by simp [orFan])),
        ⟨acc, List.mem_cons_self, fun l hl => hl⟩, by simp, ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp
  | u :: us, acc, ls, hproof, hfan, hpred => by
      have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
      have hfan₀ : ∀ c ∈ orFan us (((u, false), false) :: acc), c ∈ φ := fun c hc =>
        hfan c (List.mem_append_left _ hc)
      have hfan₁ : ∀ c ∈ orFan us (((u, true), false) :: acc), c ∈ φ := fun c hc =>
        hfan c (List.mem_append_right _ hc)
      have hpred_tail :
          ∀ w ∈ us, ∃ c ∈ ls, ∀ l ∈ c, l = ((w, false), true) ∨ l = ((w, true), true) :=
        fun w hw => hpred w (List.mem_cons_of_mem u hw)
      obtain ⟨cu, hcu_mem, hcu_sub⟩ := hpred u List.mem_cons_self
      obtain ⟨ls₁, hproof₁, ⟨r₁, hr₁_mem, hr₁_sub⟩, hlen₁, hw₁⟩ :=
        eliminate_orFan_fst_bit hproof hcu_mem hcu_sub
          (eliminate_orFan us (((u, false), false) :: acc) ls hproof hfan₀ hpred_tail)
      have hpred₁ :
          ∀ w ∈ us, ∃ c ∈ ls₁ ++ ls, ∀ l ∈ c, l = ((w, false), true) ∨ l = ((w, true), true) := by
        intro w hw
        obtain ⟨cw, hcw_mem, hcw_sub⟩ := hpred_tail w hw
        exact ⟨cw, List.mem_append_right ls₁ hcw_mem, hcw_sub⟩
      obtain ⟨ls₂, hproof₂, ⟨r₂, hr₂_mem, hr₂_sub⟩, hlen₂, hw₂⟩ :=
        eliminate_orFan_snd_bit hproof₁ hr₁_mem hr₁_sub
          (eliminate_orFan us (((u, true), false) :: acc) (ls₁ ++ ls) hproof₁ hfan₁ hpred₁)
      refine ⟨ls₂ ++ ls₁, ?_, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using hproof₂
      · exact ⟨r₂, by simpa only [List.append_assoc] using hr₂_mem, hr₂_sub⟩
      · simp only [List.length_append, List.length_cons, pow_succ]
        omega
      · intro c hc
        rcases List.mem_append.mp hc with hc₂ | hc₁
        · exact hw₂ c hc₂
        · exact hw₁ c hc₁

/-- Derive a subclause of `[((v, false), true), ((v, true), true)]` for every `v ∈ verts`
along a topologically ordered vertex list `verts`. -/
private theorem derive_all_vertices {φ : CNF (V × Bool)} (preds : V → List V) (d : ℕ) :
    ∀ (verts : List V),
      (∀ v ∈ verts, ∀ c ∈ vertexOrClauses preds v, c ∈ φ) →
      IsTopoOrdered verts preds →
      (∀ v ∈ verts, (preds v).length ≤ d) →
      ∃ ls : List (Clause (V × Bool)),
        φ.IsProof ls ∧
        (∀ v ∈ verts, ∃ c ∈ ls, ∀ l ∈ c, l = ((v, false), true) ∨ l = ((v, true), true)) ∧
        ls.length ≤ (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum ∧
        (∀ c ∈ ls, c.width ≤ d + 2) := by
  intro verts
  refine List.reverseRecOn verts ?_ ?_
  · intro _ _ _
    exact ⟨[], CNF.IsProof.nil, by simp, by simp, by simp⟩
  · intro xs v ih hclauses htopo hdeg
    have hclauses_xs : ∀ w ∈ xs, ∀ c ∈ vertexOrClauses preds w, c ∈ φ := fun w hw =>
      hclauses w (List.mem_append_left [v] hw)
    have htopo_xs : IsTopoOrdered xs preds := by
      intro l₁ w l₂ hxs
      apply htopo l₁ w (l₂ ++ [v])
      rw [hxs, List.append_assoc, List.cons_append]
    have hdeg_xs : ∀ w ∈ xs, (preds w).length ≤ d := fun w hw =>
      hdeg w (List.mem_append_left [v] hw)
    obtain ⟨ls, hproof, hderived, hlen, hw⟩ := ih hclauses_xs htopo_xs hdeg_xs
    have hfan_v : ∀ c ∈ orFan (preds v) [((v, false), true), ((v, true), true)], c ∈ φ :=
      hclauses v (List.mem_append_right xs List.mem_cons_self)
    have hpred_v :
        ∀ u ∈ preds v, ∃ c ∈ ls, ∀ l ∈ c, l = ((u, false), true) ∨ l = ((u, true), true) := by
      intro u hu
      have hu_xs : u ∈ xs := htopo xs v [] rfl u hu
      exact hderived u hu_xs
    obtain ⟨ls', hproof', ⟨cv, hcv_mem, hcv_sub⟩, hlen', hw'⟩ :=
      eliminate_orFan (preds v) [((v, false), true), ((v, true), true)] ls hproof hfan_v hpred_v
    refine ⟨ls' ++ ls, hproof', ?_, ?_, ?_⟩
    · intro w hw_mem
      rcases List.mem_append.mp hw_mem with hw_xs | hw_v
      · obtain ⟨cw, hcw_mem, hcw_sub⟩ := hderived w hw_xs
        exact ⟨cw, List.mem_append_right ls' hcw_mem, hcw_sub⟩
      · simp only [List.mem_singleton] at hw_v
        subst hw_v
        refine ⟨cv, hcv_mem, ?_⟩
        intro l hl
        have hmem := hcv_sub l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hmem
    · simp only [List.length_append, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      omega
    · intro c hc
      rcases List.mem_append.mp hc with hc' | hc_ls
      · have h1 := hw' c hc'
        have h2 := width_pair_le_two ((v, false), true) ((v, true), true)
        have h3 := hdeg v (List.mem_append_right xs List.mem_cons_self)
        omega
      · exact hw c hc_ls

/-- From a proof `ls` containing a subclause of `[((sink, false), true), ((sink, true), true)]`
and the sink clauses `sinkOrClauses sink ⊆ φ`, derive `[]` in at most `4` lines of width `≤ 1`. -/
private theorem derive_empty_of_sink {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))} {sink : V}
    (hproof : φ.IsProof ls)
    (hsink_clauses : ∀ c ∈ sinkOrClauses sink, c ∈ φ)
    {cs : Clause (V × Bool)} (hcs_mem : cs ∈ ls)
    (hcs_sub : ∀ l ∈ cs, l = ((sink, false), true) ∨ l = ((sink, true), true)) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      [] ∈ ls' ++ ls ∧
      ls'.length ≤ 4 ∧
      (∀ c ∈ ls', c.width ≤ 1) := by
  have hs0_mem : [((sink, false), false)] ∈ φ := hsink_clauses _ (by simp [sinkOrClauses])
  have hs1_mem : [((sink, true), false)] ∈ φ := hsink_clauses _ (by simp [sinkOrClauses])
  have hcs_t : ∀ l ∈ cs, l ∈ [((sink, true), true)] ∨ l = ((sink, false), true) := by
    intro l hl
    rcases hcs_sub l hl with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl List.mem_cons_self
  obtain ⟨ls₁, hproof₁, ⟨r₁, hr₁_mem, hr₁_sub⟩, hlen₁, hw₁⟩ :=
    elim_pos_literal_with_unit hproof hcs_mem hs0_mem hcs_t
  have hr₁_t : ∀ l ∈ r₁, l ∈ ([] : Clause (V × Bool)) ∨ l = ((sink, true), true) := by
    intro l hl
    have hmem := hr₁_sub l hl
    simp only [List.mem_singleton] at hmem
    exact Or.inr hmem
  obtain ⟨ls₂, hproof₂, ⟨r₂, hr₂_mem, hr₂_sub⟩, hlen₂, hw₂⟩ :=
    elim_pos_literal_with_unit hproof₁ hr₁_mem hs1_mem hr₁_t
  have hr₂_nil : r₂ = [] := List.eq_nil_iff_forall_not_mem.mpr (fun l hl => by
    have hmem := hr₂_sub l hl
    simp at hmem)
  refine ⟨ls₂ ++ ls₁, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using hproof₂
  · rw [← hr₂_nil]
    simpa only [List.append_assoc] using hr₂_mem
  · simp only [List.length_append]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc₂ | hc₁
    · have hle := hw₂ c hc₂
      simp only [Clause.width_nil] at hle
      omega
    · have hle := hw₁ c hc₁
      have hw_s := width_singleton_le_one ((sink, true), true)
      omega

/-- Explicit simultaneous size-and-width general Resolution refutation of `orPebblingCNF` on any
topologically ordered vertex list `verts` containing `sink`. -/
theorem exists_refutation_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    ∃ ls : List (Clause (V × Bool)),
      (orPebblingCNF verts preds sink).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum + 4 ∧
      (∀ c ∈ ls, c.width ≤ d + 2) := by
  have hclauses :
      ∀ v ∈ verts, ∀ c ∈ vertexOrClauses preds v, c ∈ orPebblingCNF verts preds sink := by
    intro v hv c hc
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hc⟩)
  obtain ⟨ls, hproof, hderived, hlen, hw⟩ := derive_all_vertices preds d verts hclauses htopo hdeg
  obtain ⟨cs, hcs_mem, hcs_sub⟩ := hderived sink hsink
  have hsink_cl : ∀ c ∈ sinkOrClauses sink, c ∈ orPebblingCNF verts preds sink := fun c hc =>
    List.mem_append_right _ hc
  obtain ⟨ls', hproof', hnil, hlen', hw'⟩ := derive_empty_of_sink hproof hsink_cl hcs_mem hcs_sub
  refine ⟨ls' ++ ls, hproof', hnil, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc' | hc_ls
    · have h1 := hw' c hc'
      omega
    · exact hw c hc_ls

private theorem sum_orPebbling_cost_le {V : Type*} (verts : List V) (preds : V → List V) (d : ℕ)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum ≤ (3 * 2 ^ d - 2) * verts.length := by
  have hle := List.sum_le_length_nsmul (verts.map fun v => 3 * 2 ^ (preds v).length - 2)
    (3 * 2 ^ d - 2) fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    have hpow : 2 ^ (preds v).length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (hdeg v hv)
    omega
  simpa only [List.length_map, smul_eq_mul, mul_comm] using hle

/-- Linear-size general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInSize_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInSize ((3 * 2 ^ d - 2) * verts.length + 4) := by
  obtain ⟨ls, hproof, hnil, hlen, _⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  have hsum := sum_orPebbling_cost_le verts preds d hdeg
  exact ⟨ls, hproof, hnil, le_trans hlen (by omega)⟩

/-- Constant-width general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInWidth_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInWidth (d + 2) := by
  obtain ⟨ls, hproof, hnil, _, hw⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  exact ⟨ls, hproof, hnil, hw⟩

end GeneralUpper

/-- Appending a new element `v ∈ S \ done` whose predecessors all lie in `done` preserves
`Nodup`, membership in `S`, and topological ordering. -/
private theorem topo_append_singleton {V : Type*} (preds : V → List V) {S : Finset V}
    {done : List V} {v : V} (hnodup : done.Nodup) (hsub : ∀ w ∈ done, w ∈ S)
    (htopo : IsTopoOrdered done preds) (hvS : v ∈ S) (hvNot : v ∉ done)
    (hv_preds : ∀ u ∈ preds v, u ∈ done) :
    (done ++ [v]).Nodup ∧ (∀ w ∈ done ++ [v], w ∈ S) ∧ IsTopoOrdered (done ++ [v]) preds := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton v, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    subst hab
    exact hvNot ha
  · intro w hw
    rcases List.mem_append.mp hw with hw_d | hw_v
    · exact hsub w hw_d
    · simp only [List.mem_singleton] at hw_v
      subst hw_v
      exact hvS
  · intro l₁ w l₂ heq
    cases l₂ using List.reverseRecOn with
    | nil =>
        have hleft : done = l₁ := List.append_inj_left' heq rfl
        have hright : v = w := List.singleton_inj.mp (List.append_inj_right' heq rfl)
        subst hleft
        subst hright
        exact hv_preds
    | append_singleton ys z =>
        have hcons : l₁ ++ w :: (ys ++ [z]) = (l₁ ++ w :: ys) ++ [z] := by
          simp only [List.append_assoc, List.cons_append]
        rw [hcons] at heq
        exact htopo l₁ w ys (List.append_inj_left' heq rfl)

/-- Helper producing a topologically ordered list covering a finite `preds`-closed set `S`
whenever the predecessor relation is well-founded. -/
private theorem exists_topo_list_of_wellFounded {V : Type*} (preds : V → List V)
    (hwf : WellFounded (fun u v => u ∈ preds v)) (S : Finset V)
    (hclosed : ∀ v ∈ S, ∀ u ∈ preds v, u ∈ S) :
    ∀ (k : ℕ) (done : List V),
      done.Nodup →
      (∀ v ∈ done, v ∈ S) →
      IsTopoOrdered done preds →
      S.card - done.length ≤ k →
      ∃ out : List V,
        out.Nodup ∧
        out.length = S.card ∧
        (∀ v, v ∈ out ↔ v ∈ S) ∧
        IsTopoOrdered out preds := by
  classical
  intro k
  induction k with
  | zero =>
      intro done hnodup hsub htopo hrem
      have hcard : done.toFinset.card = done.length := List.toFinset_card_of_nodup hnodup
      have hfin_sub : done.toFinset ⊆ S := fun v hv => hsub v (List.mem_toFinset.mp hv)
      have hle : done.length ≤ S.card := by
        rw [← hcard]
        exact Finset.card_le_card hfin_sub
      have heq_set : done.toFinset = S := Finset.eq_of_subset_of_card_le hfin_sub (by omega)
      refine ⟨done, hnodup, by omega, ?_, htopo⟩
      intro v
      rw [← heq_set, List.mem_toFinset]
  | succ k ih =>
      intro done hnodup hsub htopo hrem
      by_cases hfull : ∀ v ∈ S, v ∈ done
      · have hcard : done.toFinset.card = done.length := List.toFinset_card_of_nodup hnodup
        have hfin_sub : done.toFinset ⊆ S := fun v hv => hsub v (List.mem_toFinset.mp hv)
        have hS_sub : S ⊆ done.toFinset := fun v hv => List.mem_toFinset.mpr (hfull v hv)
        have heq_set : done.toFinset = S := Finset.Subset.antisymm hfin_sub hS_sub
        refine ⟨done, hnodup, ?_, fun v => ⟨hsub v, hfull v⟩, htopo⟩
        rw [← hcard, heq_set]
      · push Not at hfull
        let remSet : Set V := {v | v ∈ S ∧ v ∉ done}
        have hne : remSet.Nonempty := by
          obtain ⟨v, hvS, hvNot⟩ := hfull
          exact ⟨v, hvS, hvNot⟩
        let v := hwf.min remSet hne
        obtain ⟨hvS, hvNot⟩ := hwf.min_mem remSet hne
        have hv_preds : ∀ u ∈ preds v, u ∈ done := by
          intro u hu
          have huS : u ∈ S := hclosed v hvS u hu
          by_contra huNot
          exact hwf.not_lt_min remSet ⟨huS, huNot⟩ hu
        obtain ⟨hnodup', hsub', htopo'⟩ :=
          topo_append_singleton preds hnodup hsub htopo hvS hvNot hv_preds
        have hrem' : S.card - (done ++ [v]).length ≤ k := by
          simp only [List.length_append, List.length_singleton]
          omega
        exact ih (done ++ [v]) hnodup' hsub' htopo' hrem'

section GeneralUpperWellFounded

variable {V : Type*} [DecidableEq V]

private theorem exists_refutation_orPebblingCNF_of_wellFounded (verts : List V)
    (preds : V → List V) (sink : V) (d : ℕ)
    (hwf : WellFounded (fun u v => u ∈ preds v))
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    ∃ ls : List (Clause (V × Bool)),
      (orPebblingCNF verts preds sink).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ (3 * 2 ^ d - 2) * verts.length + 4 ∧
      (∀ c ∈ ls, c.width ≤ d + 2) := by
  have hclosedS : ∀ v ∈ verts.toFinset, ∀ u ∈ preds v, u ∈ verts.toFinset := by
    intro v hv u hu
    exact List.mem_toFinset.mpr (hclosed v (List.mem_toFinset.mp hv) u hu)
  obtain ⟨out, _, hout_len, hout_mem, hout_topo⟩ :=
    exists_topo_list_of_wellFounded preds hwf verts.toFinset hclosedS verts.toFinset.card []
      List.nodup_nil (by simp) (by intro l₁ v l₂ h; cases l₁ <;> cases h) (by simp)
  have hsink_out : sink ∈ out := (hout_mem sink).mpr (List.mem_toFinset.mpr hsink)
  have hdeg_out : ∀ v ∈ out, (preds v).length ≤ d := fun v hv =>
    hdeg v (List.mem_toFinset.mp ((hout_mem v).mp hv))
  obtain ⟨ls, hproof, hnil, hlen, hw⟩ :=
    exists_refutation_orPebblingCNF out preds sink d hout_topo hsink_out hdeg_out
  have hsub_cnf : orPebblingCNF out preds sink ⊆ orPebblingCNF verts preds sink := by
    intro c hc
    rcases List.mem_append.mp hc with hflat | hs
    · obtain ⟨v, hv_out, hcv⟩ := List.mem_flatMap.mp hflat
      have hv_verts : v ∈ verts := List.mem_toFinset.mp ((hout_mem v).mp hv_out)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv_verts, hcv⟩)
    · exact List.mem_append_right _ hs
  have hsum := sum_orPebbling_cost_le out preds d hdeg_out
  have hout_le : out.length ≤ verts.length := by
    rw [hout_len]
    exact List.toFinset_card_le verts
  have hmul : (3 * 2 ^ d - 2) * out.length ≤ (3 * 2 ^ d - 2) * verts.length :=
    Nat.mul_le_mul_left _ hout_le
  exact ⟨ls, hproof.mono hsub_cnf, hnil, by omega, hw⟩

/-- Linear-size general Resolution upper bound for `orPebblingCNF` on any (not necessarily ordered)
well-founded bounded-indegree DAG whose vertex list is closed under `preds`. -/
theorem refutableInSize_orPebblingCNF_of_wellFounded (verts : List V) (preds : V → List V)
    (sink : V) (d : ℕ)
    (hwf : WellFounded (fun u v => u ∈ preds v))
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInSize ((3 * 2 ^ d - 2) * verts.length + 4) := by
  obtain ⟨ls, hproof, hnil, hlen, _⟩ :=
    exists_refutation_orPebblingCNF_of_wellFounded verts preds sink d hwf hclosed hsink hdeg
  exact ⟨ls, hproof, hnil, hlen⟩

/-- Constant-width general Resolution upper bound for `orPebblingCNF` on any (not necessarily
ordered) well-founded bounded-indegree DAG whose vertex list is closed under `preds`. -/
theorem refutableInWidth_orPebblingCNF_of_wellFounded (verts : List V) (preds : V → List V)
    (sink : V) (d : ℕ)
    (hwf : WellFounded (fun u v => u ∈ preds v))
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInWidth (d + 2) := by
  obtain ⟨ls, hproof, hnil, _, hw⟩ :=
    exists_refutation_orPebblingCNF_of_wellFounded verts preds sink d hwf hclosed hsink hdeg
  exact ⟨ls, hproof, hnil, hw⟩

end GeneralUpperWellFounded

section PyramidUpper

private def pyramidLevelVertices (h l : ℕ) : List (PyramidVertex h) :=
  (List.range (h + 1 - l)).attach.map fun ⟨p, hp⟩ =>
    ⟨l, p, by
      have hlt : p < h + 1 - l := List.mem_range.mp hp
      omega⟩

private theorem pyramidVertices_eq_flatMap (h : ℕ) :
    PyramidVertex.vertices h = (List.range (h + 1)).flatMap (pyramidLevelVertices h) :=
  rfl

private theorem pyramidLevelVertices_length (h l : ℕ) :
    (pyramidLevelVertices h l).length = h + 1 - l := by
  simp [pyramidLevelVertices]

private theorem level_eq_of_mem_pyramidLevelVertices {h l : ℕ} {v : PyramidVertex h}
    (hv : v ∈ pyramidLevelVertices h l) : v.level = l := by
  simp only [pyramidLevelVertices, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
  obtain ⟨p, _, rfl⟩ := hv
  rfl

private theorem pyramidPreds_length_of_level_eq_zero {h : ℕ} {v : PyramidVertex h}
    (hv : v.level = 0) : (PyramidVertex.preds h v).length = 0 := by
  simp [PyramidVertex.length_preds, hv]

private theorem pyramidPreds_length_of_level_ne_zero {h : ℕ} {v : PyramidVertex h}
    (hv : v.level ≠ 0) : (PyramidVertex.preds h v).length = 2 := by
  simp [PyramidVertex.length_preds, hv]

private theorem pyramidLevel_cost_sum_zero (h : ℕ) :
    ((pyramidLevelVertices h 0).map fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2).sum =
      h + 1 := by
  have hmap :
      ((pyramidLevelVertices h 0).map fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2) =
        List.replicate (pyramidLevelVertices h 0).length 1 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rw [pyramidPreds_length_of_level_eq_zero (level_eq_of_mem_pyramidLevelVertices hv)]
    rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, pyramidLevelVertices_length]
  omega

private theorem pyramidLevel_cost_sum_succ (h k : ℕ) :
    ((pyramidLevelVertices h (k + 1)).map
      fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2).sum = 10 * (h - k) := by
  have hmap :
      ((pyramidLevelVertices h (k + 1)).map
        fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2) =
        List.replicate (pyramidLevelVertices h (k + 1)).length 10 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hlv := level_eq_of_mem_pyramidLevelVertices hv
    rw [pyramidPreds_length_of_level_ne_zero (by omega)]
    rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, pyramidLevelVertices_length]
  have hsub : h + 1 - (k + 1) = h - k := by omega
  rw [hsub, Nat.mul_comm]

private theorem sum_range_ten_sub (h : ℕ) :
    ((List.range h).map fun k => 10 * (h - k)).sum = 5 * h ^ 2 + 5 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have hcomp :
          ((fun k => 10 * (h + 1 - k)) ∘ Nat.succ) = (fun k => 10 * (h - k)) := by
        funext k
        simp only [Function.comp_apply, Nat.succ_sub_succ]
      rw [hcomp, ih, Nat.sub_zero]
      ring

private theorem pyramid_cost_sum (h : ℕ) :
    ((PyramidVertex.vertices h).map fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2).sum =
      5 * h ^ 2 + 6 * h + 1 := by
  rw [pyramidVertices_eq_flatMap, List.sum_map_flatMap, List.range_succ_eq_map,
    List.map_cons, List.sum_cons, pyramidLevel_cost_sum_zero, List.map_map]
  have hcomp :
      ((fun l =>
          ((pyramidLevelVertices h l).map
            fun v => 3 * 2 ^ (PyramidVertex.preds h v).length - 2).sum) ∘
        Nat.succ) = (fun k => 10 * (h - k)) := by
    funext k
    exact pyramidLevel_cost_sum_succ h k
  rw [hcomp, sum_range_ten_sub]
  ring

/-- Explicit simultaneous size-and-width general Resolution refutation of `pyramidOrPebblingCNF h`:
at most `5 * h ^ 2 + 6 * h + 5` lines, every clause of width at most `4`. -/
theorem exists_refutation_pyramidOrPebblingCNF (h : ℕ) :
    ∃ ls : List (Clause (PyramidVertex h × Bool)),
      (pyramidOrPebblingCNF h).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ 5 * h ^ 2 + 6 * h + 5 ∧
      (∀ c ∈ ls, c.width ≤ 4) := by
  obtain ⟨ls, hproof, hnil, hlen, hw⟩ :=
    exists_refutation_orPebblingCNF (PyramidVertex.vertices h) (PyramidVertex.preds h)
      (PyramidVertex.top h) 2 (isTopoOrdered_pyramidVertices h)
      (PyramidVertex.mem_vertices h (PyramidVertex.top h))
      (fun v _ => length_pyramidPreds_le_two h v)
  rw [pyramid_cost_sum h] at hlen
  exact ⟨ls, hproof, hnil, by omega, hw⟩

/-- Linear-size general Resolution upper bound for `pyramidOrPebblingCNF h`. -/
theorem refutableInSize_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).RefutableInSize (5 * h ^ 2 + 6 * h + 5) := by
  obtain ⟨ls, hproof, hnil, hlen, _⟩ := exists_refutation_pyramidOrPebblingCNF h
  exact ⟨ls, hproof, hnil, hlen⟩

/-- Constant-width (width `4`) general Resolution upper bound for `pyramidOrPebblingCNF h`. -/
theorem refutableInWidth_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).RefutableInWidth 4 := by
  obtain ⟨ls, hproof, hnil, _, hw⟩ := exists_refutation_pyramidOrPebblingCNF h
  exact ⟨ls, hproof, hnil, hw⟩

end PyramidUpper

private theorem mem_vertexOrClauses_pos {V : Type*} {preds : V → List V} {v : V}
    {c : Cslib.Logic.PL.Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) (b : Bool) :
    ((v, b), true) ∈ c := by
  obtain ⟨hacc, _, _⟩ := mem_orFan_literals _ _ hc
  cases b
  · exact hacc _ List.mem_cons_self
  · exact hacc _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem exists_neg_mem_of_mem_vertexOrClauses {V : Type*} {preds : V → List V} {v : V}
    {c : Cslib.Logic.PL.Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v)
    {u : V} (hu : u ∈ preds v) :
    ∃ b : Bool, ((u, b), false) ∈ c := by
  obtain ⟨_, hus, _⟩ := mem_orFan_literals _ _ hc
  exact hus u hu

private def Consistent {V : Type*} (P : Finset V) (bitOf : V → Bool) (F : Finset V)
    (σ : V × Bool → Bool) : Prop :=
  (∀ u ∈ P, σ (u, bitOf u) = true ∧ σ (u, !(bitOf u)) = false) ∧
  (∀ v ∈ F, σ (v, false) = false ∧ σ (v, true) = false)

private def defaultAssign {V : Type*} [DecidableEq V]
    (P : Finset V) (bitOf : V → Bool) : V × Bool → Bool
  | (v, b) => decide (v ∈ P ∧ b = bitOf v)

private theorem consistent_defaultAssign {V : Type*} [DecidableEq V]
    {P F : Finset V} (bitOf : V → Bool) (hdisj : Disjoint P F) :
    Consistent P bitOf F (defaultAssign P bitOf) := by
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_⟩⟩
  · simp only [defaultAssign, decide_eq_true_eq, hu, and_self]
  · simp only [defaultAssign, decide_eq_false_iff_not, not_and]
    intro _
    cases bitOf u <;> decide
  · have hvP : v ∉ P := Finset.disjoint_right.mp hdisj hv
    simp only [defaultAssign, decide_eq_false_iff_not, hvP, false_and, not_false_eq_true]
  · have hvP : v ∉ P := Finset.disjoint_right.mp hdisj hv
    simp only [defaultAssign, decide_eq_false_iff_not, hvP, false_and, not_false_eq_true]

private theorem consistent_update_of_not_mem {V : Type*} [DecidableEq V]
    {P F : Finset V} {bitOf : V → Bool} {σ : V × Bool → Bool}
    (hσ : Consistent P bitOf F σ) {v : V} (hvP : v ∉ P) (hvF : v ∉ F) (a b : Bool) :
    Consistent P bitOf F (Function.update σ (v, a) b) := by
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · have huv : u ≠ v := fun h => hvP (h ▸ hu)
    have h1 : (u, bitOf u) ≠ (v, a) := fun h => huv (congrArg Prod.fst h)
    have h2 : (u, !(bitOf u)) ≠ (v, a) := fun h => huv (congrArg Prod.fst h)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hσ.1 u hu
  · have hwv : w ≠ v := fun h => hvF (h ▸ hw)
    have h1 : (w, false) ≠ (v, a) := fun h => hwv (congrArg Prod.fst h)
    have h2 : (w, true) ≠ (v, a) := fun h => hwv (congrArg Prod.fst h)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hσ.2 w hw

/-- Leaf case of the black-pebbling simulation: a leaf clause falsified by every consistent
assignment must be a vertex clause for some `v ∈ F` whose predecessors all lie in `P`, so placing
a single pebble on `v` succeeds within budget `P.card + 1`. -/
private theorem blackPebble_step_of_leaf {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (c : Clause (V × Bool)) {P F : Finset V} {bitOf : V → Bool}
    (hdisj : Disjoint P F) (hsink : sink ∈ F)
    (ht : ∀ σ, Consistent P bitOf F σ →
      c ∈ orPebblingCNF verts preds sink ∧ c.eval σ = false) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.leaf c :
        DecisionTree (V × Bool) (Clause (V × Bool))).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  let σ₀ : V × Bool → Bool := defaultAssign P bitOf
  have hσ₀ : Consistent P bitOf F σ₀ := consistent_defaultAssign bitOf hdisj
  obtain ⟨hc_mem, hc_false⟩ := ht σ₀ hσ₀
  unfold orPebblingCNF at hc_mem
  rcases List.mem_append.mp hc_mem with hc_vert | hc_sink
  · rcases List.mem_flatMap.mp hc_vert with ⟨v, _, hcv⟩
    have hvF : v ∈ F := by
      by_contra hvF
      by_cases hvP : v ∈ P
      · have hlit :=
          (Clause.eval_eq_false_iff σ₀ c).1 hc_false _ (mem_vertexOrClauses_pos hcv (bitOf v))
        rw [(hσ₀.1 v hvP).1] at hlit
        cases hlit
      · let σ₁ : V × Bool → Bool := Function.update σ₀ (v, false) true
        have hσ₁ : Consistent P bitOf F σ₁ :=
          consistent_update_of_not_mem hσ₀ hvP hvF false true
        have hlit := (Clause.eval_eq_false_iff σ₁ c).1 (ht σ₁ hσ₁).2 _
          (mem_vertexOrClauses_pos hcv false)
        simp only [σ₁, Function.update_self] at hlit
        cases hlit
    have hpredP : ∀ u, G.Adj u v → u ∈ P := by
      intro u huv
      rcases exists_neg_mem_of_mem_vertexOrClauses hcv (hpreds u v huv) with ⟨a, ha_mem⟩
      have hlit := (Clause.eval_eq_false_iff σ₀ c).1 hc_false _ ha_mem
      by_contra huP
      have hval : σ₀ (u, a) = false := by
        simp only [σ₀, defaultAssign, decide_eq_false_iff_not, huP, false_and, not_false_eq_true]
      rw [hval] at hlit
      cases hlit
    refine ⟨[Move.place v], insert v P, ?_, Finset.subset_insert v P, v, hvF,
      Finset.mem_insert_self v P⟩
    refine LTS.MTr.stepL ?_ LTS.MTr.refl
    rw [blackPebbleGame_tr]
    refine ⟨BlackStep.place hpredP, ?_⟩
    rw [DecisionTree.rank_leaf]
    exact (Finset.card_insert_le v P).trans (by omega)
  · exfalso
    have hsink_vals := hσ₀.2 sink hsink
    simp only [sinkOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hc_sink
    rcases hc_sink with rfl | rfl
    · have hlit := (Clause.eval_eq_false_iff σ₀ _).1 hc_false _ List.mem_cons_self
      rw [hsink_vals.1] at hlit
      cases hlit
    · have hlit := (Clause.eval_eq_false_iff σ₀ _).1 hc_false _ List.mem_cons_self
      rw [hsink_vals.2] at hlit
      cases hlit

/-- After reaching a configuration `C₁` containing `P' = insert v P` from `P`, clear `C₁ \ P'`
and descend into a subtree `tSub` whose pebbled budget fits within the parent budget. -/
private theorem blackPebble_descend_after_pebble {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    {v : V} {b bv : Bool} {t₀ t₁ tSub : DecisionTree (V × Bool) (Clause (V × Bool))}
    {P F C₁ : Finset V} {bitOf : V → Bool} {ms₁ : List (Move V)}
    (hdisj : Disjoint P F) (hsink : sink ∈ F) (hvP : v ∉ P) (hvF : v ∉ F)
    (hmtr₁' : (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr
      P ms₁ C₁)
    (hPC₁ : P ⊆ C₁) (hv_C₁ : v ∈ C₁)
    (hbud : (insert v P).card + tSub.rank + 1 ≤
      P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)
    (ht : ∀ σ, Consistent P bitOf F σ →
      (DecisionTree.node (v, b) t₀ t₁).eval σ ∈ orPebblingCNF verts preds sink ∧
        ((DecisionTree.node (v, b) t₀ t₁).eval σ).eval σ = false)
    (ihSub : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        tSub.eval σ ∈ orPebblingCNF verts preds sink ∧ (tSub.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + tSub.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C)
    (heval : ∀ σ, Consistent (insert v P) (Function.update bitOf v bv) F σ →
      tSub.eval σ = (DecisionTree.node (v, b) t₀ t₁).eval σ) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  let P' : Finset V := insert v P
  have hP'_sub : P' ⊆ C₁ := Finset.insert_subset_iff.mpr ⟨hv_C₁, hPC₁⟩
  have hC₁_card : C₁.card ≤ P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1 :=
    card_le_of_blackPebbleGame_mTr hmtr₁' (by omega)
  rcases exists_blackPebbleGame_mTr_sdiff (G := G) hC₁_card (C₁ \ P') with ⟨ms₂, hmtr₂⟩
  rw [Finset.sdiff_sdiff_eq_self hP'_sub] at hmtr₂
  have hdisj_P' : Disjoint P' F := Finset.disjoint_insert_left.mpr ⟨hvF, hdisj⟩
  have htSub : ∀ σ, Consistent P' (Function.update bitOf v bv) F σ →
      tSub.eval σ ∈ orPebblingCNF verts preds sink ∧ (tSub.eval σ).eval σ = false := fun σ hσ => by
    have hσ_old : Consistent P bitOf F σ :=
      ⟨fun u hu => by
        have huv : u ≠ v := fun h => hvP (h ▸ hu)
        simpa only [Function.update_of_ne huv bv bitOf] using
          hσ.1 u (Finset.mem_insert_of_mem hu),
        hσ.2⟩
    rw [heval σ hσ]
    exact ht σ hσ_old
  rcases ihSub P' F (Function.update bitOf v bv) hdisj_P' hsink htSub with
    ⟨ms₃, C₃, hmtr₃, hP'C₃, hx₃⟩
  exact ⟨(ms₁ ++ ms₂) ++ ms₃, C₃,
    LTS.MTr.comp _ (LTS.MTr.comp _ hmtr₁' hmtr₂) (blackPebbleGame_mTr_mono hbud hmtr₃),
    (Finset.subset_insert v P).trans hP'C₃, hx₃⟩

/-- Unseen-vertex branch (`v ∉ P`, `v ∉ F`) of the black-pebbling simulation: first pebble into
`insert v F` along `t₀`; if `v` is reached, keep a pebble on `v` and descend into the lower-rank
child. -/
private theorem blackPebble_step_of_node_unseen {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    {v : V} {b : Bool} {t₀ t₁ : DecisionTree (V × Bool) (Clause (V × Bool))}
    {P F : Finset V} {bitOf : V → Bool}
    (hdisj : Disjoint P F) (hsink : sink ∈ F) (hvP : v ∉ P) (hvF : v ∉ F)
    (ht : ∀ σ, Consistent P bitOf F σ →
      (DecisionTree.node (v, b) t₀ t₁).eval σ ∈ orPebblingCNF verts preds sink ∧
        ((DecisionTree.node (v, b) t₀ t₁).eval σ).eval σ = false)
    (ih₀ : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + t₀.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C)
    (ih₁ : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        t₁.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₁.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + t₁.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  have hrank_eq := DecisionTree.rank_node (v, b) t₀ t₁
  have hrank₀ : t₀.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
    rw [hrank_eq]
    split_ifs <;> omega
  have hdisj_F' : Disjoint P (insert v F) := Finset.disjoint_insert_right.mpr ⟨hvP, hdisj⟩
  have hsink_F' : sink ∈ insert v F := Finset.mem_insert_of_mem hsink
  have ht₀_F' : ∀ σ, Consistent P bitOf (insert v F) σ →
      t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false := by
    intro σ hσ
    have hσ_old : Consistent P bitOf F σ :=
      ⟨hσ.1, fun w hw => hσ.2 w (Finset.mem_insert_of_mem hw)⟩
    have hval : σ (v, b) = false := by
      have hv_vals := hσ.2 v (Finset.mem_insert_self v F)
      cases b
      · exact hv_vals.1
      · exact hv_vals.2
    have hstep := ht σ hσ_old
    simp only [DecisionTree.eval_node, hval, Bool.cond_false] at hstep
    exact hstep
  rcases ih₀ P (insert v F) bitOf hdisj_F' hsink_F' ht₀_F' with
    ⟨ms₁, C₁, hmtr₁, hPC₁, x₁, hx₁_mem, hx₁_C₁⟩
  have hmtr₁' :
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms₁ C₁ :=
    blackPebbleGame_mTr_mono (by omega) hmtr₁
  rcases Finset.mem_insert.mp hx₁_mem with hx₁v | hx₁F
  · have hv_C₁ : v ∈ C₁ := hx₁v ▸ hx₁_C₁
    have hP'_card : (insert v P).card = P.card + 1 := Finset.card_insert_of_notMem hvP
    by_cases hlt : t₀.rank < t₁.rank
    · refine blackPebble_descend_after_pebble hdisj hsink hvP hvF hmtr₁' hPC₁ hv_C₁
        (bv := !b) (by rw [hP'_card, hrank_eq]; split_ifs <;> omega) ht ih₀ fun σ hσ => ?_
      have hval : σ (v, b) = false := by
        have hv_neg := (hσ.1 v (Finset.mem_insert_self v P)).2
        rw [Function.update_self v (!b) bitOf, Bool.not_not] at hv_neg
        exact hv_neg
      simp only [DecisionTree.eval_node, hval, Bool.cond_false]
    · refine blackPebble_descend_after_pebble hdisj hsink hvP hvF hmtr₁' hPC₁ hv_C₁
        (bv := b) (by rw [hP'_card, hrank_eq]; split_ifs <;> omega) ht ih₁ fun σ hσ => ?_
      have hval : σ (v, b) = true := by
        have hv_pos := (hσ.1 v (Finset.mem_insert_self v P)).1
        rw [Function.update_self v b bitOf] at hv_pos
        exact hv_pos
      simp only [DecisionTree.eval_node, hval, Bool.cond_true]
  · exact ⟨ms₁, C₁, hmtr₁', hPC₁, x₁, hx₁F, hx₁_C₁⟩

private theorem exists_blackPebbleGame_mTr_of_consistent
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (t : DecisionTree (V × Bool) (Clause (V × Bool))) :
    ∀ (P F : Finset V) (bitOf : V → Bool),
      Disjoint P F →
      sink ∈ F →
      (∀ σ, Consistent P bitOf F σ →
        t.eval σ ∈ orPebblingCNF verts preds sink ∧ (t.eval σ).eval σ = false) →
      ∃ ms C,
        (blackPebbleGame G (P.card + t.rank + 1)).MTr P ms C ∧
        P ⊆ C ∧
        ∃ x ∈ F, x ∈ C := by
  induction t with
  | leaf c =>
      intro P F bitOf hdisj hsink ht
      exact blackPebble_step_of_leaf hpreds c hdisj hsink fun σ hσ => by
        simpa only [DecisionTree.eval_leaf] using ht σ hσ
  | node q t₀ t₁ ih₀ ih₁ =>
      rcases q with ⟨v, b⟩
      intro P F bitOf hdisj hsink ht
      have hrank_eq := DecisionTree.rank_node (v, b) t₀ t₁
      have hrank₀ : t₀.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
        rw [hrank_eq]
        split_ifs <;> omega
      have hrank₁ : t₁.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
        rw [hrank_eq]
        split_ifs <;> omega
      by_cases hvP : v ∈ P
      · by_cases hb : b = bitOf v
        · have ht₁ : ∀ σ, Consistent P bitOf F σ →
              t₁.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₁.eval σ).eval σ = false := by
            intro σ hσ
            have hval : σ (v, b) = true := hb ▸ (hσ.1 v hvP).1
            have hstep := ht σ hσ
            simp only [DecisionTree.eval_node, hval, Bool.cond_true] at hstep
            exact hstep
          rcases ih₁ P F bitOf hdisj hsink ht₁ with ⟨ms, C, hmtr, hPC, hx⟩
          exact ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
        · have hb' : b = !(bitOf v) := by
            cases b <;> cases hbv : bitOf v
            · exact absurd hbv.symm hb
            · rfl
            · rfl
            · exact absurd hbv.symm hb
          have ht₀ : ∀ σ, Consistent P bitOf F σ →
              t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false := by
            intro σ hσ
            have hval : σ (v, b) = false := hb' ▸ (hσ.1 v hvP).2
            have hstep := ht σ hσ
            simp only [DecisionTree.eval_node, hval, Bool.cond_false] at hstep
            exact hstep
          rcases ih₀ P F bitOf hdisj hsink ht₀ with ⟨ms, C, hmtr, hPC, hx⟩
          exact ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
      · by_cases hvF : v ∈ F
        · have ht₀ : ∀ σ, Consistent P bitOf F σ →
              t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false := by
            intro σ hσ
            have hval : σ (v, b) = false := by
              cases b
              · exact (hσ.2 v hvF).1
              · exact (hσ.2 v hvF).2
            have hstep := ht σ hσ
            simp only [DecisionTree.eval_node, hval, Bool.cond_false] at hstep
            exact hstep
          rcases ih₀ P F bitOf hdisj hsink ht₀ with ⟨ms, C, hmtr, hPC, hx⟩
          exact ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
        · exact blackPebble_step_of_node_unseen hdisj hsink hvP hvF ht ih₀ ih₁

/-- Any decision tree finding a falsified clause of `orPebblingCNF verts preds sink` induces a
black pebbling of `sink` in `G` using at most `t.rank + 1` pebbles
[BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblable_of_findsFalsifiedClause_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    Cslib.Pebbling.BlackPebblable G (t.rank + 1) sink := by
  rcases exists_blackPebbleGame_mTr_of_consistent hpreds t ∅ {sink} (fun _ => false)
      (Finset.disjoint_empty_left {sink}) (Finset.mem_singleton_self sink)
      (fun σ _ => ht σ) with ⟨ms, C, hmtr, _, x, hx_mem, hx_C⟩
  simp only [Finset.card_empty, Nat.zero_add] at hmtr
  rw [Finset.mem_singleton] at hx_mem
  subst hx_mem
  exact ⟨ms, C, hmtr, hx_C⟩

/-- The black pebbling price of `sink` is at most `t.rank + 1` for every DPLL search tree `t`
finding a falsified clause of `orPebblingCNF verts preds sink`
[BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblingPrice_le_rank_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    Cslib.Pebbling.blackPebblingPrice G sink ≤ t.rank + 1 :=
  Cslib.Pebbling.blackPebblingPrice_le
    (blackPebblable_of_findsFalsifiedClause_orPebblingCNF hpreds ht)

/-- The black pebbling price of `sink` is at most `d.strahler + 1` for every tree-like Resolution
refutation `d` of `orPebblingCNF verts preds sink`
[BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblingPrice_le_strahler_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (d : (orPebblingCNF verts preds sink).Derivation []) :
    Cslib.Pebbling.blackPebblingPrice G sink ≤ d.strahler + 1 := by
  have hprice :=
    blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds d.findsFalsifiedClause_toDecisionTree
  rwa [← d.strahler_eq_rank_toDecisionTree] at hprice

/-- Every tree-like Resolution refutation `d` of `orPebblingCNF verts preds sink` satisfies
`2 ^ blackPebblingPrice G sink ≤ d.size + 1`
[BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (d : (orPebblingCNF verts preds sink).Derivation []) :
    2 ^ Cslib.Pebbling.blackPebblingPrice G sink ≤ d.size + 1 := by
  have hle := blackPebblingPrice_le_strahler_add_one_orPebblingCNF hpreds d
  exact (Nat.pow_le_pow_right (by omega) hle).trans d.two_pow_strahler_add_one_le

/-- Every DPLL decision tree `t` finding a falsified clause of `orPebblingCNF verts preds sink`
has at least `2 ^ (blackPebblingPrice G sink - 1)` leaves [BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    2 ^ (Cslib.Pebbling.blackPebblingPrice G sink - 1) ≤ t.leafCount := by
  have hle := blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds ht
  have hsub : Cslib.Pebbling.blackPebblingPrice G sink - 1 ≤ t.rank := by omega
  exact (Nat.pow_le_pow_right (by omega) hsub).trans t.two_pow_rank_le_leafCount

/-- Tree-like Resolution lower bound on Cook's height-`h` pyramid `Π_h`: for `h ≥ 1`, every
tree-like refutation `d` of `pyramidOrPebblingCNF h` satisfies `2 ^ (h + 2) ≤ d.size + 1`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_le_size_add_one_pyramidOrPebblingCNF {h : ℕ} (hh : 1 ≤ h)
    (d : (pyramidOrPebblingCNF h).Derivation []) :
    2 ^ (h + 2) ≤ d.size + 1 := by
  have hlb := two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF
    (G := Cslib.Pebbling.pyramid h)
    (fun u v hadj => (PyramidVertex.mem_preds_iff_adj h u v).2 hadj) d
  rwa [Cslib.Pebbling.blackPebblingPrice_pyramid_top (by omega)] at hlb

/-- DPLL search-tree leaf lower bound on Cook's height-`h` pyramid `Π_h`: for `h ≥ 1`, every
decision tree `t` finding a falsified clause of `pyramidOrPebblingCNF h` satisfies
`2 ^ (h + 1) ≤ t.leafCount` [Cook1974, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_le_leafCount_pyramidOrPebblingCNF {h : ℕ} (hh : 1 ≤ h)
    (t : Cslib.DecisionTree (Cslib.Pebbling.PyramidVertex h × Bool)
      (Cslib.Logic.PL.Clause (Cslib.Pebbling.PyramidVertex h × Bool)))
    (ht : t.FindsFalsifiedClause (pyramidOrPebblingCNF h)) :
    2 ^ (h + 1) ≤ t.leafCount := by
  have hlb := two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF
    (G := Cslib.Pebbling.pyramid h)
    (fun u v hadj => (PyramidVertex.mem_preds_iff_adj h u v).2 hadj) ht
  rw [Cslib.Pebbling.blackPebblingPrice_pyramid_top (by omega)] at hlb
  have hsub : h + 2 - 1 = h + 1 := by omega
  rwa [hsub] at hlb

section RelabelTransfers

private theorem clause_width_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (c : Clause V) :
    (c.relabel f).width = c.width := by
  unfold Clause.width Clause.relabel
  have himg : (c.map (Prod.map f id)).toFinset = c.toFinset.image (Prod.map f id) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [himg]
  refine Finset.card_image_of_injective _ ?_
  intro lit₁ lit₂ hEq
  cases lit₁ with
  | mk v₁ b₁ =>
    cases lit₂ with
    | mk v₂ b₂ =>
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
      exact Prod.ext (hf hEq.1) hEq.2

private theorem isProof_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {ls : List (Clause V)}
    (hproof : φ.IsProof ls) :
    (φ.relabel f).IsProof (ls.map (Clause.relabel f)) := by
  induction hproof with
  | nil => exact CNF.IsProof.nil
  | mem _ hc ih =>
    exact CNF.IsProof.mem ih (List.mem_map_of_mem hc)
  | resolvent v _ hc₁ hc₂ hpos hneg ih =>
    rw [List.map_cons, Clause.relabel_resolvent hf]
    refine CNF.IsProof.resolvent (f v) ih
      (List.mem_map_of_mem hc₁) (List.mem_map_of_mem hc₂) ?_ ?_
    · exact List.mem_map_of_mem (f := Prod.map f id) hpos
    · exact List.mem_map_of_mem (f := Prod.map f id) hneg

private theorem refutableInSize_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    (φ.relabel f).RefutableInSize s := by
  rcases h with ⟨ls, hproof, hnil, hlen⟩
  refine ⟨ls.map (Clause.relabel f), isProof_relabel_of_injective hf hproof, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨[], hnil, rfl⟩
  · simpa only [List.length_map] using hlen

private theorem refutableInWidth_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {w : ℕ}
    (h : φ.RefutableInWidth w) :
    (φ.relabel f).RefutableInWidth w := by
  rcases h with ⟨ls, hproof, hnil, hwid⟩
  refine ⟨ls.map (Clause.relabel f), isProof_relabel_of_injective hf hproof, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨[], hnil, rfl⟩
  · intro c hc
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [clause_width_relabel_of_injective hf]
    exact hwid c₀ hc₀

private theorem treeLike_size_lb_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {B : ℕ}
    (hlb : ∀ d : φ.Derivation [], B ≤ d.size + 1)
    (d : (φ.relabel f).Derivation []) :
    B ≤ d.size + 1 := by
  rcases CNF.Derivation.exists_size_eq_of_relabel hf d with ⟨d', hEq⟩
  rw [← hEq]
  exact hlb d'

private theorem dpll_leafCount_lb_relabel_of_injective {V W : Type*}
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {B : ℕ}
    (hlb : ∀ t : DecisionTree V (Clause V), t.FindsFalsifiedClause φ → B ≤ t.leafCount)
    (t : DecisionTree W (Clause W)) (ht : t.FindsFalsifiedClause (φ.relabel f)) :
    B ≤ t.leafCount := by
  classical
  obtain ⟨d, hd⟩ := ht.exists_derivation_leafCount_le
  obtain ⟨d', hs⟩ := CNF.Derivation.exists_size_eq_of_relabel hf d
  have h₁ := d.two_mul_leafCount_toDecisionTree
  have h₂ := d'.two_mul_leafCount_toDecisionTree
  have hle := hlb d'.toDecisionTree d'.findsFalsifiedClause_toDecisionTree
  omega

end RelabelTransfers

section PyramidVarEquiv

/-- Explicit computable equivalence `PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2))`. -/
@[expose] def pyramidOrVarEquiv (h : ℕ) : PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2)) where
  toFun
    | (v, b) =>
      ⟨2 * v.index + (if b then 1 else 0), by
        have hlt := v.index_lt
        have h2 := PyramidVertex.two_mul_count h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  invFun i :=
    ((PyramidVertex.equivFin h).symm ⟨i.val / 2, by
      have hlt := i.isLt
      have h2 := PyramidVertex.two_mul_count h
      omega⟩,
      decide (i.val % 2 = 1))
  left_inv
    | (v, b) => by
      have hdiv : (2 * v.index + if b then 1 else 0) / 2 = v.index := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          omega
      have hmod : decide ((2 * v.index + if b then 1 else 0) % 2 = 1) = b := by
        cases b <;> simp
      have hfin : (⟨(2 * v.index + if b then 1 else 0) / 2, by
          have hlt := v.index_lt
          have h2 := PyramidVertex.two_mul_count h
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩ :
          Fin (PyramidVertex.count h)) = PyramidVertex.equivFin h v :=
        Fin.ext (hdiv.trans (PyramidVertex.val_equivFin h v).symm)
      refine Prod.ext ?_ hmod
      dsimp only
      rw [hfin]
      exact (PyramidVertex.equivFin h).left_inv v
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hval : (PyramidVertex.equivFin h ((PyramidVertex.equivFin h).symm ⟨i.val / 2, by
        have hlt := i.isLt
        have h2 := PyramidVertex.two_mul_count h
        omega⟩)).val = i.val / 2 :=
      congrArg Fin.val ((PyramidVertex.equivFin h).right_inv _)
    rw [← PyramidVertex.val_equivFin, hval]
    by_cases hodd : i.val % 2 = 1 <;> simp [hodd] <;> omega

/-- The `Fin ((h + 1) * (h + 2))`-indexed version of `pyramidOrPebblingCNF h`. -/
@[expose] def pyramidOrPebblingCNFFin (h : ℕ) : CNF (Fin ((h + 1) * (h + 2))) :=
  (pyramidOrPebblingCNF h).relabel (pyramidOrVarEquiv h)

end PyramidVarEquiv

section SuperpolyArithmetic

/-- For every polynomial `C * N ^ k` in `N = (h + 1) * (h + 2)`, `2 ^ (h + 1)` eventually
exceeds `C * N ^ k` (via `Cslib.PolynomiallyBounded.eventually_lt_two_pow`). -/
private theorem exists_superpoly_pyramid_threshold (k C : ℕ) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h → C * ((h + 1) * (h + 2)) ^ k < 2 ^ (h + 1) := by
  have hp : Cslib.PolynomiallyBounded fun n : ℕ => 2 * C * n ^ (2 * k) := by fun_prop
  rcases Filter.eventually_atTop.1 hp.eventually_lt_two_pow with ⟨n₀, hn₀⟩
  refine ⟨max 1 n₀, le_max_left 1 n₀, ?_⟩
  intro h hh
  have hge : n₀ ≤ h + 2 := le_trans (le_max_right 1 n₀) (by omega)
  have hdom := hn₀ (h + 2) hge
  have hbase : (h + 1) * (h + 2) ≤ (h + 2) ^ 2 := by nlinarith
  have hpow : ((h + 1) * (h + 2)) ^ k ≤ (h + 2) ^ (2 * k) := by
    calc
      ((h + 1) * (h + 2)) ^ k ≤ ((h + 2) ^ 2) ^ k := Nat.pow_le_pow_left hbase k
      _ = (h + 2) ^ (2 * k) := (pow_mul (h + 2) 2 k).symm
  have hmul : 2 * (C * ((h + 1) * (h + 2)) ^ k) < 2 * 2 ^ (h + 1) := by
    have h2pow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
      rw [pow_succ]
      ring
    rw [← h2pow]
    calc
      2 * (C * ((h + 1) * (h + 2)) ^ k)
          = (2 * C) * ((h + 1) * (h + 2)) ^ k := by ring
      _ ≤ (2 * C) * (h + 2) ^ (2 * k) := Nat.mul_le_mul_left _ hpow
      _ < 2 ^ (h + 2) := hdom
  omega

/-- Clause count `2 * h ^ 2 + 3 * h + 3` is at most `2 * N` for `N = (h + 1) * (h + 2)`. -/
private theorem pyramid_clause_count_le_two_mul_vars (h : ℕ) :
    2 * h ^ 2 + 3 * h + 3 ≤ 2 * ((h + 1) * (h + 2)) := by
  nlinarith

/-- General Resolution proof size `5 * h ^ 2 + 6 * h + 5` is at most `5 * N` for
`N = (h + 1) * (h + 2)`. -/
private theorem pyramid_res_size_le_five_mul_vars (h : ℕ) :
    5 * h ^ 2 + 6 * h + 5 ≤ 5 * ((h + 1) * (h + 2)) := by
  nlinarith

end SuperpolyArithmetic

section MainSeparation

private theorem cnf_separation_relabel_of_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {φ : CNF V} {m w s r B_tree B_dpll : ℕ}
    (hunsat : ¬ φ.Satisfiable)
    (hlen : φ.length = m)
    (hwid : ∀ c ∈ φ, c.width ≤ w)
    (hsize : φ.RefutableInSize s)
    (hrwid : φ.RefutableInWidth r)
    (htree : ∀ d : φ.Derivation [], B_tree ≤ d.size + 1)
    (hdpll : ∀ t : DecisionTree V (Clause V), t.FindsFalsifiedClause φ → B_dpll ≤ t.leafCount) :
    ¬ (φ.relabel e).Satisfiable ∧
    (φ.relabel e).length = m ∧
    (∀ c ∈ φ.relabel e, c.width ≤ w) ∧
    (φ.relabel e).RefutableInSize s ∧
    (φ.relabel e).RefutableInWidth r ∧
    (∀ d : (φ.relabel e).Derivation [], B_tree ≤ d.size + 1) ∧
    (∀ t : DecisionTree W (Clause W),
      t.FindsFalsifiedClause (φ.relabel e) → B_dpll ≤ t.leafCount) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsat
    exact hunsat ((CNF.satisfiable_relabel e.injective φ).mp hsat)
  · exact (List.length_map _).trans hlen
  · intro c hc
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [clause_width_relabel_of_injective e.injective]
    exact hwid c₀ hc₀
  · exact refutableInSize_relabel_of_injective e.injective hsize
  · exact refutableInWidth_relabel_of_injective e.injective hrwid
  · exact treeLike_size_lb_relabel_of_injective e.injective htree
  · exact dpll_leafCount_lb_relabel_of_injective e.injective hdpll

/-- Main theorem (Tree-like vs. General Resolution exponential separation via `Peb_{Π_h}[∨₂]`):
for every height `h : ℕ`, `pyramidOrPebblingCNF h` is an unsatisfiable 4-CNF of exact length
`2 * h ^ 2 + 3 * h + 3` admitting a linear-size (`≤ 5 * h ^ 2 + 6 * h + 5`), width-`4` general
Resolution refutation, whereas for every `h ≥ 1`, every tree-like Resolution refutation has size
at least `2 ^ (h + 2) - 1` and every DPLL search tree has at least `2 ^ (h + 1)` leaves
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramid_or_pebbling_tree_vs_general_resolution_separation (h : ℕ) :
    ¬ (pyramidOrPebblingCNF h).Satisfiable ∧
    (pyramidOrPebblingCNF h).length = 2 * h ^ 2 + 3 * h + 3 ∧
    (∀ c ∈ pyramidOrPebblingCNF h, c.width ≤ 4) ∧
    (pyramidOrPebblingCNF h).RefutableInSize (5 * h ^ 2 + 6 * h + 5) ∧
    (pyramidOrPebblingCNF h).RefutableInWidth 4 ∧
    (1 ≤ h →
      (∀ d : (pyramidOrPebblingCNF h).Derivation [], 2 ^ (h + 2) ≤ d.size + 1) ∧
      (∀ t : Cslib.DecisionTree (Cslib.Pebbling.PyramidVertex h × Bool)
              (Cslib.Logic.PL.Clause (Cslib.Pebbling.PyramidVertex h × Bool)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNF h) → 2 ^ (h + 1) ≤ t.leafCount)) :=
  ⟨not_satisfiable_pyramidOrPebblingCNF h,
    pyramidOrPebblingCNF_length h,
    fun _ hc => width_le_four_pyramidOrPebblingCNF h hc,
    refutableInSize_pyramidOrPebblingCNF h,
    refutableInWidth_pyramidOrPebblingCNF h,
    fun hh => ⟨two_pow_le_size_add_one_pyramidOrPebblingCNF hh,
      two_pow_le_leafCount_pyramidOrPebblingCNF hh⟩⟩

/-- Unconditional `Fin ((h + 1) * (h + 2))`-indexed separation theorem for
`pyramidOrPebblingCNFFin h`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramidOrPebblingCNFFin_separation (h : ℕ) :
    ¬ (pyramidOrPebblingCNFFin h).Satisfiable ∧
    (pyramidOrPebblingCNFFin h).length = 2 * h ^ 2 + 3 * h + 3 ∧
    (∀ c ∈ pyramidOrPebblingCNFFin h, c.width ≤ 4) ∧
    (pyramidOrPebblingCNFFin h).RefutableInSize (5 * h ^ 2 + 6 * h + 5) ∧
    (pyramidOrPebblingCNFFin h).RefutableInWidth 4 ∧
    (1 ≤ h →
      (∀ d : (pyramidOrPebblingCNFFin h).Derivation [], 2 ^ (h + 2) ≤ d.size + 1) ∧
      (∀ t : DecisionTree (Fin ((h + 1) * (h + 2))) (Clause (Fin ((h + 1) * (h + 2)))),
        t.FindsFalsifiedClause (pyramidOrPebblingCNFFin h) → 2 ^ (h + 1) ≤ t.leafCount)) := by
  obtain ⟨hunsat, hlen, hwid, hsize, hrwid, hlb⟩ :=
    pyramid_or_pebbling_tree_vs_general_resolution_separation h
  obtain ⟨hunsatF, hlenF, hwidF, hsizeF, hrwidF, htreeF, hdpllF⟩ :=
    cnf_separation_relabel_of_equiv (pyramidOrVarEquiv h)
      (B_tree := if 1 ≤ h then 2 ^ (h + 2) else 0)
      (B_dpll := if 1 ≤ h then 2 ^ (h + 1) else 0)
      hunsat hlen hwid hsize hrwid
      (fun d => by
        split_ifs with hh
        · exact (hlb hh).1 d
        · exact Nat.zero_le _)
      (fun t ht => by
        split_ifs with hh
        · exact (hlb hh).2 t ht
        · exact Nat.zero_le _)
  refine ⟨hunsatF, hlenF, hwidF, hsizeF, hrwidF, fun hh => ?_⟩
  simp only [hh, ↓reduceIte] at htreeF hdpllF
  exact ⟨htreeF, hdpllF⟩

/-- Unconditional asymptotic superpolynomial separation on `Fin ((h + 1) * (h + 2))`:
for every polynomial `C * N ^ k`, all sufficiently large pyramids yield unsatisfiable 4-CNFs on
`N = (h + 1) * (h + 2)` variables with `≤ 2 * N` clauses and general Resolution refutations of
size `≤ 5 * N` and width `≤ 4`, while every tree-like Resolution refutation has size `> C * N ^ k`
and every DPLL search tree has leaf count `> C * N ^ k`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramidOrPebblingCNFFin_superpolynomial_separation (k C : ℕ) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      let N := (h + 1) * (h + 2)
      let φ := pyramidOrPebblingCNFFin h
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 * N ∧
      (∀ c ∈ φ, c.width ≤ 4) ∧
      φ.RefutableInSize (5 * N) ∧
      φ.RefutableInWidth 4 ∧
      (∀ d : φ.Derivation [], C * N ^ k < d.size) ∧
      (∀ t : DecisionTree (Fin N) (Clause (Fin N)),
        t.FindsFalsifiedClause φ → C * N ^ k < t.leafCount) := by
  rcases exists_superpoly_pyramid_threshold k C with ⟨h₀, hh₀, hdom⟩
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh
  have hh1 : 1 ≤ h := le_trans hh₀ hh
  obtain ⟨hunsat, hlen, hwid, hsize, hrwid, hlb⟩ := pyramidOrPebblingCNFFin_separation h
  obtain ⟨htree, hdpll⟩ := hlb hh1
  have hgt := hdom h hh
  refine ⟨hunsat, ?_, hwid, ?_, hrwid, ?_, ?_⟩
  · rw [hlen]
    exact pyramid_clause_count_le_two_mul_vars h
  · exact hsize.mono (pyramid_res_size_le_five_mul_vars h)
  · intro d
    have hd := htree d
    have hpow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
      rw [pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega
  · intro t ht
    exact lt_of_lt_of_le hgt (hdpll t ht)

end MainSeparation

end Cslib.Logic.PL.CNF.PyramidOrPebbling

end
