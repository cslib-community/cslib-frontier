/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superconcentrators and Depth-Two Constructions

Directed acyclic `n`-superconcentrators, their edge count and longest-path depth, the complete
bipartite depth-1 construction, and an unconditional depth-2 `n`-superconcentrator construction
with `O(n (log n)²)` directed edges via dyadic matching layers and Menger's theorem.

## Main definitions

* `Cslib.Digraph.Superconcentrator`: topologically ordered DAG
  with `n` inputs and `n` outputs supporting `k` vertex-disjoint directed paths between any equal-
  size input and output subsets.
* `Cslib.Digraph.Superconcentrator.edgeCount`,
  `Cslib.Digraph.Superconcentrator.depth`: size and longest-path
  depth of a superconcentrator.
* `Cslib.Digraph.completeBipartiteSuperconcentrator`: depth-1
  `n`-superconcentrator with `n²` edges.

## Main results

* `Cslib.Digraph.completeBipartiteSuperconcentrator_edgeCount`,
  `Cslib.Digraph.completeBipartiteSuperconcentrator_depth`:
  size and depth bounds for the complete bipartite construction.
* `Cslib.Digraph.exists_depth_two_superconcentrator`: for every
  `n : ℕ`, there exists a depth-2 `n`-superconcentrator with at most
  `80 * n * (Nat.log 2 n + 2) ^ 2` directed edges.
-/

public section

namespace Cslib.Digraph

/-- An `n`-superconcentrator: a directed acyclic graph with `n` designated
inputs and `n` designated outputs such that for every `k ≤ n` and every `k`-element subsets of
inputs and outputs, there exist `k` pairwise vertex-disjoint directed paths from the chosen inputs
to the chosen outputs. -/
structure Superconcentrator (n : ℕ) where
  /-- Number of vertices in the DAG. -/
  numVerts : ℕ
  /-- Outgoing neighbors of each vertex. -/
  outEdges : Fin numVerts → Finset (Fin numVerts)
  /-- Acyclicity in topological order. -/
  acyclic : ∀ u v, v ∈ outEdges u → u < v
  /-- The `n` designated input vertices. -/
  inputs : Fin n ↪ Fin numVerts
  /-- The `n` designated output vertices. -/
  outputs : Fin n ↪ Fin numVerts
  /-- Inputs have in-degree zero. -/
  inputs_indeg_zero : ∀ i u, inputs i ∉ outEdges u
  /-- Outputs have out-degree zero. -/
  outputs_outdeg_zero : ∀ j, outEdges (outputs j) = ∅
  /-- Inputs and outputs are disjoint. -/
  disjoint_io : ∀ i j, inputs i ≠ outputs j
  /-- The superconcentrator vertex-disjoint paths property. -/
  concentrates : ∀ (k : ℕ) (A B : Finset (Fin n)), A.card = k → B.card = k →
    ∃ P : Fin k → List (Fin numVerts),
      (∀ t : Fin k, ∃ a ∈ A, ∃ b ∈ B,
        ({ Adj := fun u v => v ∈ outEdges u } : Digraph (Fin numVerts)).IsDipath
          (inputs a) (outputs b) (P t)) ∧
      Pairwise fun t₁ t₂ => (P t₁).Disjoint (P t₂)

namespace Superconcentrator

/-- Underlying digraph of a superconcentrator. -/
@[expose]
def toDigraph {n : ℕ} (G : Superconcentrator n) : Digraph (Fin G.numVerts) where
  Adj u v := v ∈ G.outEdges u

/-- Size (number of directed edges) of a superconcentrator. -/
def edgeCount {n : ℕ} (G : Superconcentrator n) : ℕ :=
  ∑ u : Fin G.numVerts, (G.outEdges u).card

lemma edgeCount_eq {n : ℕ} (G : Superconcentrator n) :
    G.edgeCount = ∑ u : Fin G.numVerts, (G.outEdges u).card := by
  rfl

/-- Longest path length ending at vertex `v` in a DAG (depth of `v`). -/
def vertexDepth {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) : ℕ :=
  (Finset.univ.filter fun u => v ∈ G.outEdges u).attach.sup fun u =>
    G.vertexDepth u.val + 1
termination_by v.val
decreasing_by exact Fin.lt_def.mp (G.acyclic u.val v (Finset.mem_filter.mp u.property).2)

/-- Depth (length of the longest directed path) of a superconcentrator. -/
def depth {n : ℕ} (G : Superconcentrator n) : ℕ :=
  Finset.univ.sup G.vertexDepth

/-- Incoming neighbors of a vertex in a superconcentrator. -/
def inEdges {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) : Finset (Fin G.numVerts) :=
  Finset.univ.filter fun u => v ∈ G.outEdges u

lemma mem_inEdges_iff {n : ℕ} (G : Superconcentrator n) {u v : Fin G.numVerts} :
    u ∈ G.inEdges v ↔ v ∈ G.outEdges u := by
  simp [inEdges]


lemma depth_le_iff {n : ℕ} (G : Superconcentrator n) (d : ℕ) :
    G.depth ≤ d ↔ ∀ v : Fin G.numVerts, G.vertexDepth v ≤ d := by
  simp [depth, Finset.sup_le_iff]

lemma vertexDepth_eq {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) :
    G.vertexDepth v =
      (Finset.univ.filter fun u => v ∈ G.outEdges u).attach.sup fun u =>
        G.vertexDepth u.val + 1 := by
  rw [vertexDepth]

lemma vertexDepth_le_depth {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) :
    G.vertexDepth v ≤ G.depth :=
  Finset.le_sup (f := G.vertexDepth) (Finset.mem_univ v)

end Superconcentrator


open Finset Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Depth-1 Complete Bipartite Superconcentrator (Base Case) -/

section BaseSuperconcentrator

/-- Complete bipartite `n`-superconcentrator of depth `≤ 1` and `n * n` edges. -/
def completeBipartiteSuperconcentrator (n : ℕ) : Superconcentrator n where
  numVerts := 2 * n
  outEdges u :=
    if u.val < n then Finset.univ.filter fun v => n ≤ v.val
    else ∅
  acyclic u v hv := by
    split_ifs at hv with hu
    · have hvn : n ≤ v.val := (Finset.mem_filter.mp hv).2
      exact Fin.lt_def.mpr (by omega)
    · exact absurd hv (Finset.notMem_empty _)
  inputs := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => by
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext this⟩
  outputs := ⟨fun j => ⟨n + j.val, by omega⟩, fun _ _ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩
  inputs_indeg_zero i u hu := by
    split_ifs at hu with hu'
    · have := (Finset.mem_filter.mp hu).2; change n ≤ i.val at this; omega
    · exact absurd hu (Finset.notMem_empty _)
  outputs_outdeg_zero j := by
    have hnot : ¬ (n + j.val < n) := by omega
    exact ite_eq_right hnot
  disjoint_io i j h := by
    have := congrArg Fin.val h; change i.val = n + j.val at this; omega
  concentrates k A B hA hB := by
    classical
    let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let P : Fin k → List (Fin (2 * n)) := fun t =>
      [⟨(eA t).val.val, by omega⟩, ⟨n + (eB t).val.val, by omega⟩]
    refine ⟨P, fun t => ⟨(eA t).val, (eA t).property, (eB t).val, (eB t).property, ?_⟩, ?_⟩
    · refine ⟨?_, rfl, rfl, ?_⟩
      · dsimp only [P]
        rw [List.nodup_cons]
        refine ⟨fun h => ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton] at h
        have := congrArg Fin.val h; dsimp at this; omega
      · rw [List.isChain_cons_cons]
        refine ⟨?_, List.isChain_singleton _⟩
        change (⟨n + (eB t).val.val, _⟩ : Fin (2 * n)) ∈
          (if (eA t).val.val < n then Finset.univ.filter fun v => n ≤ v.val else ∅)
        rw [ite_eq_left (eA t).val.isLt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro t₁ t₂ hne x hx1 hx2
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · have hval := congrArg Fin.val h
        exact hne (eA.injective (Subtype.ext (Fin.ext hval)))
      · have hval := congrArg Fin.val h; dsimp at hval; omega
      · have hval := congrArg Fin.val h; dsimp at hval; omega
      · have hval := congrArg Fin.val h
        exact hne (eB.injective (Subtype.ext (Fin.ext (by dsimp at hval; omega))))

lemma completeBipartiteSuperconcentrator_edgeCount (n : ℕ) :
    (completeBipartiteSuperconcentrator n).edgeCount = n * n := by
  rw [Superconcentrator.edgeCount_eq]
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun u => u.val < n
  have hcardS : S.card = n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine Finset.card_bij (fun (u : Fin (2 * n)) hu =>
      (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin n)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
    · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  have hcardT : (Finset.univ.filter fun v : Fin (2 * n) => n ≤ v.val).card = n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine Finset.card_bij (fun (v : Fin (2 * n)) _ => (⟨v.val - n, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro i _
      exact ⟨⟨n + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩
  calc ∑ u : Fin (2 * n), ((completeBipartiteSuperconcentrator n).outEdges u).card
      = ∑ u ∈ S, n := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hlt : u.val < n := (Finset.mem_filter.mp hu).2
          change (if u.val < n then
            Finset.univ.filter fun v : Fin (2 * n) => n ≤ v.val else ∅).card = n
          rw [ite_eq_left hlt, hcardT]
        · intro u _ hnot
          have hge : ¬ u.val < n := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          change (if u.val < n then
            Finset.univ.filter fun v : Fin (2 * n) => n ≤ v.val else ∅).card = 0
          rw [ite_eq_right hge, Finset.card_empty]
    _ = n * n := by simp [hcardS]

lemma completeBipartiteSuperconcentrator_depth (n : ℕ) :
    (completeBipartiteSuperconcentrator n).depth ≤ 1 := by
  rw [Superconcentrator.depth_le_iff]
  intro v
  rw [Superconcentrator.vertexDepth_eq]
  refine Finset.sup_le fun u _ => ?_
  have hu_adj : v ∈ (completeBipartiteSuperconcentrator n).outEdges u.val :=
    (Finset.mem_filter.mp u.property).2
  have hu_lt : u.val.val < n := by
    by_contra hge
    change v ∈ (if u.val.val < n then
      Finset.univ.filter fun z : Fin (2 * n) => n ≤ z.val else ∅) at hu_adj
    rw [ite_eq_right hge] at hu_adj
    exact Finset.notMem_empty _ hu_adj
  have hu_dep0 : (completeBipartiteSuperconcentrator n).vertexDepth u.val = 0 := by
    rw [Superconcentrator.vertexDepth_eq]
    have hemp : (Finset.univ.filter fun w =>
        u.val ∈ (completeBipartiteSuperconcentrator n).outEdges w) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw
      change u.val ∈ (if w.val < n then
        Finset.univ.filter fun z : Fin (2 * n) => n ≤ z.val else ∅) at hw
      split_ifs at hw with h
      · have := (Finset.mem_filter.mp hw).2; omega
      · exact Finset.notMem_empty _ hw
    simp [hemp]
  omega

end BaseSuperconcentrator

/-! ### 2. Depth-2 `n`-Superconcentrator of Size `O(n (log n)²)` -/

section DepthTwoSuperconcentrator

/-- Elementary pure-`ℕ` binomial lower bound `(a + b) ^ k ≥ a ^ k + k * a ^ (k - 1) * b`. -/
private lemma add_pow_ge_linear (a b : ℕ) :
    ∀ k : ℕ, 1 ≤ k → a ^ k + k * a ^ (k - 1) * b ≤ (a + b) ^ k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := ih (by omega)
    have hmul : (a + b) * (a ^ (m + 1) + (m + 1) * a ^ m * b) ≤ (a + b) * (a + b) ^ (m + 1) :=
      Nat.mul_le_mul_left (a + b) hstep
    rw [← pow_succ'] at hmul
    have hexp : a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b ≤
        (a + b) * (a ^ (m + 1) + (m + 1) * a ^ m * b) := by
      have : (a + b) * (a ^ (m + 1) + (m + 1) * a ^ m * b) =
          a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b + (m + 1) * a ^ m * b ^ 2 := by ring
      omega
    exact hexp.trans hmul

/-- Key pure-`ℕ` decay step: for `1 ≤ r < n` and `k = n / r + 1`, `2 * (n - r) ^ k < n ^ k`. -/
private lemma two_mul_sub_pow_lt {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    2 * (n - r) ^ (n / r + 1) < n ^ (n / r + 1) := by
  let k := n / r + 1
  have hkr : n < k * r := by
    have hdm := Nat.div_add_mod n r
    have hmod : n % r < r := Nat.mod_lt n (by omega)
    have : k * r = r * (n / r) + r := by dsimp [k]; ring
    omega
  have ha_pos : 0 < n - r := by omega
  have hk_pos : 1 ≤ k := Nat.succ_pos _
  have hlin := add_pow_ge_linear (n - r) r k hk_pos
  rw [Nat.sub_add_cancel (by omega : r ≤ n)] at hlin
  have hstrict : (n - r) ^ k < k * (n - r) ^ (k - 1) * r := by
    have hpow : (n - r) ^ k = (n - r) * (n - r) ^ (k - 1) := by
      dsimp only [k]; rw [Nat.add_sub_cancel, pow_succ']
    rw [hpow, show k * (n - r) ^ (k - 1) * r = (k * r) * (n - r) ^ (k - 1) by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha_pos)
  linarith

/-- Pure-`ℕ` finite-counting existence of a single dyadic bipartite covering layer: for `1 ≤ r ≤ n`
and `L = Nat.log 2 n + 1`, there exists `f : Fin (4 * r) → Fin ((L + 4) * (n / r + 1)) → Fin n`
such that every `r`-subset of `Fin n` has at least `3 * r` neighbors in `Fin (4 * r)`. -/
private lemma exists_dyadic_layer {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let L := Nat.log 2 n + 1
    let d := (L + 4) * (n / r + 1)
    ∃ f : Fin (4 * r) → Fin d → Fin n,
      ∀ A : Finset (Fin n), A.card = r →
        3 * r ≤ (Finset.univ.filter fun u : Fin (4 * r) => ∃ l : Fin d, f u l ∈ A).card := by
  classical
  intro L d
  let M := 4 * r
  let Ω := Fin M → Fin d → Fin n
  let Bad (A : Finset (Fin n)) (T : Finset (Fin M)) : Finset Ω :=
    Finset.univ.filter fun f : Ω => ∀ u ∈ T, ∀ l : Fin d, f u l ∉ A
  -- Count `Bad A T` when `|A| = r` and `|T| = r`: equals `(n - r) ^ (r * d) * n ^ (3 * r * d)`.
  have hBad_card : ∀ (A : Finset (Fin n)) (T : Finset (Fin M)),
      A.card = r → T.card = r →
      (Bad A T).card = (n - r) ^ (r * d) * n ^ (3 * r * d) := by
    intro A T hA hT
    let Dom := (T → Fin d → {x : Fin n // x ∉ A}) × (({u : Fin M // u ∉ T}) → Fin d → Fin n)
    let toBad : Dom → Ω := fun p u l =>
      if hu : u ∈ T then (p.1 ⟨u, hu⟩ l).val else p.2 ⟨u, hu⟩ l
    have hbij : Bad A T = Finset.univ.image toBad := by
      ext f
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨(fun u l => ⟨f u.val l, hf u.val u.property l⟩, fun u l => f u.val l), ?_⟩
        ext u l
        dsimp only [toBad]
        split_ifs with hu <;> rfl
      · rintro ⟨p, rfl⟩ u hu l
        dsimp only [toBad]
        rw [dite_eq_left hu]
        exact (p.1 ⟨u, hu⟩ l).property
    have hinj : Function.Injective toBad := by
      intro p₁ p₂ h
      apply Prod.ext
      · ext u l
        have := congrFun (congrFun h u.val) l
        dsimp only [toBad] at this
        rw [dite_eq_left u.property, dite_eq_left u.property] at this
        exact congrArg Fin.val (by simpa using this)
      · ext u l
        have := congrFun (congrFun h u.val) l
        dsimp only [toBad] at this
        rw [dite_eq_right u.property, dite_eq_right u.property] at this
        exact congrArg Fin.val this
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hAc : Fintype.card {x : Fin n // x ∉ A} = n - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA]
    have hTc : Fintype.card {u : Fin M // u ∉ T} = 3 * r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT]
      dsimp [M]; omega
    dsimp only [Dom]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, hT, hAc, hTc, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← pow_mul, Nat.mul_comm d r, Nat.mul_comm d (3 * r)]
  let Pairs := (Finset.powersetCard r (Finset.univ : Finset (Fin n))) ×ˢ
    (Finset.powersetCard r (Finset.univ : Finset (Fin M)))
  let AllBad : Finset Ω := Pairs.biUnion fun p => Bad p.1 p.2
  have htot : Fintype.card Ω = n ^ (r * d) * n ^ (3 * r * d) := by
    dsimp only [Ω]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1; dsimp [M]; ring
  have hPairs_card : Pairs.card ≤ 2 ^ ((L + 4) * r) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 : Nat.choose n r ≤ 2 ^ (L * r) := by
      have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) n
      have hch_le : Nat.choose n r ≤ n ^ r := by
        have hfac : r.factorial * Nat.choose n r = n.descFactorial r :=
          (Nat.descFactorial_eq_factorial_mul_choose n r).symm
        have h1' : Nat.choose n r ≤ r.factorial * Nat.choose n r :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        exact (h1'.trans (le_of_eq hfac)).trans (Nat.descFactorial_le_pow n r)
      calc Nat.choose n r ≤ n ^ r := hch_le
        _ ≤ (2 ^ L) ^ r := Nat.pow_le_pow_left (le_of_lt hn_lt) r
        _ = 2 ^ (L * r) := by rw [← pow_mul]
    have h2 : (Finset.powersetCard r (Finset.univ : Finset (Fin M))).card ≤ 2 ^ (4 * r) := by
      calc _ ≤ (Finset.univ : Finset (Fin M)).powerset.card :=
              Finset.card_le_card fun x hx =>
                Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hx).1
        _ = 2 ^ (4 * r) := by simp [M]
    calc Nat.choose n r * (Finset.powersetCard r (Finset.univ : Finset (Fin M))).card
        ≤ 2 ^ (L * r) * 2 ^ (4 * r) := Nat.mul_le_mul h1 h2
      _ = 2 ^ ((L + 4) * r) := by rw [← pow_add, ← Nat.add_mul]
  have hstrict : 2 ^ ((L + 4) * r) * (n - r) ^ (r * d) < n ^ (r * d) := by
    by_cases heq : r = n
    · subst heq
      have hd_pos : 0 < d := Nat.mul_pos (by dsimp [L]; omega) (Nat.succ_pos _)
      have hrd : 1 ≤ r * d := Nat.mul_pos hr1 hd_pos
      rw [Nat.sub_self, zero_pow (by omega), mul_zero]
      exact Nat.pow_pos (by omega)
    · have hrn' : r < n := lt_of_le_of_ne hrn heq
      have hbase := two_mul_sub_pow_lt hr1 hrn'
      have hpow := Nat.pow_lt_pow_left hbase (by positivity : (L + 4) * r ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
      have hexp : (n / r + 1) * ((L + 4) * r) = r * d := by dsimp [d]; ring
      rwa [hexp] at hpow
  have hAllBad_lt : AllBad.card < Fintype.card Ω := by
    calc AllBad.card
        ≤ ∑ p ∈ Pairs, (Bad p.1 p.2).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ Pairs, ((n - r) ^ (r * d) * n ^ (3 * r * d)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          exact hBad_card p.1 p.2 (Finset.mem_powersetCard.mp hp1).2
            (Finset.mem_powersetCard.mp hp2).2
      _ = Pairs.card * ((n - r) ^ (r * d) * n ^ (3 * r * d)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ ((L + 4) * r) * ((n - r) ^ (r * d) * n ^ (3 * r * d)) :=
          Nat.mul_le_mul_right _ hPairs_card
      _ = (2 ^ ((L + 4) * r) * (n - r) ^ (r * d)) * n ^ (3 * r * d) := by ring
      _ < n ^ (r * d) * n ^ (3 * r * d) :=
          Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (by omega))
      _ = Fintype.card Ω := htot.symm
  have hex_good : ∃ f : Ω, f ∉ AllBad := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset Ω) ⊆ AllBad := fun f _ => h f
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨f, hf⟩ := hex_good
  refine ⟨f, fun A hA => ?_⟩
  by_contra hlt
  push Not at hlt
  let N_A := Finset.univ.filter fun u : Fin M => ∃ l : Fin d, f u l ∈ A
  have hcomp_card : r ≤ (Finset.univ \ N_A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [M, N_A] at hlt ⊢; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_card
  apply hf
  refine Finset.mem_biUnion.mpr ⟨(A, T), Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu l hmem => ?_⟩⟩
  have hnotN : u ∉ N_A := (Finset.mem_sdiff.mp (hTsub hu)).2
  exact hnotN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hmem⟩)

/-- For every `n : ℕ`, there exists an
`n`-superconcentrator `G` of depth `≤ 2` and edge count `≤ 80 * n * (Nat.log 2 n + 2) ^ 2`
(`n^{1 + o(1)}`). -/
theorem exists_depth_two_superconcentrator (n : ℕ) :
    ∃ G : Superconcentrator n,
      G.depth ≤ 2 ∧ G.edgeCount ≤ 80 * n * (Nat.log 2 n + 2) ^ 2 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨completeBipartiteSuperconcentrator 0,
      (completeBipartiteSuperconcentrator_depth 0).trans (by decide), ?_⟩
    rw [completeBipartiteSuperconcentrator_edgeCount]; simp
  have hn_pos : 1 ≤ n := by omega
  let L := Nat.log 2 n + 1
  -- For each dyadic scale `j : Fin L`, `r j = 2 ^ j.val ≤ n` and middle block size `4 * r j`.
  have hr_le : ∀ j : Fin L, 2 ^ j.val ≤ n := fun j =>
    Nat.pow_le_of_le_log hn0 (by dsimp [L] at j; omega)
  let d_of (j : Fin L) : ℕ := (L + 4) * (n / (2 ^ j.val) + 1)
  have hlayer : ∀ j : Fin L, ∃ f : Fin (4 * 2 ^ j.val) → Fin (d_of j) → Fin n,
      ∀ A : Finset (Fin n), A.card = 2 ^ j.val →
        3 * 2 ^ j.val ≤ (Finset.univ.filter fun u => ∃ l, f u l ∈ A).card := fun j =>
    exists_dyadic_layer (Nat.one_le_two_pow) (hr_le j)
  choose fLayer hfLayer using hlayer
  -- Encode middle vertices `M_type := Σ j : Fin L, Fin (4 * 2 ^ j.val)` via `Fin M`.
  let M_type := Σ j : Fin L, Fin (4 * 2 ^ j.val)
  let M : ℕ := Fintype.card M_type
  let eM : M_type ≃ Fin M := Fintype.equivFin M_type
  -- Vertex layout: `[0, n)` = inputs, `[n, n + M)` = middle, `[n + M, 2 * n + M)` = outputs.
  let V := n + M + n
  let nbrs (m : M_type) : Finset (Fin n) :=
    Finset.univ.image (fLayer m.1 m.2)
  have hnbrs_card : ∀ m : M_type, (nbrs m).card ≤ d_of m.1 := fun m =>
    Finset.card_image_le.trans (by simp)
  let outE (u : Fin V) : Finset (Fin V) :=
    if hu : u.val < n then
      -- Input `i`: connect to all middle vertices `m` having `⟨u.val, hu⟩ ∈ nbrs m`.
      Finset.univ.filter fun v : Fin V =>
        ∃ hv : n ≤ v.val ∧ v.val < n + M,
          ⟨u.val, hu⟩ ∈ nbrs (eM.symm ⟨v.val - n, by omega⟩)
    else if hm : u.val < n + M then
      -- Middle vertex `m`: connect to all outputs `j ∈ nbrs m`.
      (nbrs (eM.symm ⟨u.val - n, by omega⟩)).image fun j : Fin n => ⟨n + M + j.val, by omega⟩
    else ∅
  have hacyc : ∀ u v : Fin V, v ∈ outE u → u < v := by
    intro u v hv
    dsimp only [outE] at hv
    by_cases hu : u.val < n
    · rw [dite_eq_left hu] at hv
      obtain ⟨⟨hv1, _⟩, _⟩ := (Finset.mem_filter.mp hv).2
      exact Fin.lt_def.mpr (by omega)
    · rw [dite_eq_right hu] at hv
      by_cases hm : u.val < n + M
      · rw [dite_eq_left hm] at hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact Fin.lt_def.mpr (by dsimp; omega)
      · rw [dite_eq_right hm] at hv
        exact absurd hv (Finset.notMem_empty _)
  let inEmb : Fin n ↪ Fin V :=
    ⟨fun i => ⟨i.val, by dsimp [V]; omega⟩, fun _ _ h => by
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext this⟩
  let outEmb : Fin n ↪ Fin V :=
    ⟨fun j => ⟨n + M + j.val, by dsimp [V]; omega⟩, fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hinEmb_val : ∀ i : Fin n, (inEmb i).val = i.val := fun _ => rfl
  have houtEmb_val : ∀ j : Fin n, (outEmb j).val = n + M + j.val := fun _ => rfl
  let G : Superconcentrator n :=
    { numVerts := V
      outEdges := outE
      acyclic := hacyc
      inputs := inEmb
      outputs := outEmb
      inputs_indeg_zero := fun i u hu => by
        have := hacyc u (inEmb i) hu
        dsimp only [outE] at hu
        by_cases h1 : u.val < n
        · rw [dite_eq_left h1] at hu
          obtain ⟨⟨hge, _⟩, _⟩ := (Finset.mem_filter.mp hu).2
          rw [hinEmb_val] at hge; omega
        · rw [dite_eq_right h1] at hu
          by_cases h2 : u.val < n + M
          · rw [dite_eq_left h2] at hu
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
            have hv := congrArg Fin.val hj; rw [hinEmb_val] at hv; dsimp at hv; omega
          · rw [dite_eq_right h2] at hu; exact Finset.notMem_empty _ hu
      outputs_outdeg_zero := fun j => by
        dsimp only [outE]
        rw [dite_eq_right (by rw [houtEmb_val]; omega),
          dite_eq_right (by rw [houtEmb_val]; omega)]
      disjoint_io := fun i j h => by
        have hv := congrArg Fin.val h; rw [hinEmb_val, houtEmb_val] at hv; omega
      concentrates := fun k A B hA hB => by
        -- Use Menger's theorem (`exists_vertexDisjoint_iff_forall_isSeparator`)!
        let D : Digraph (Fin V) := { Adj := fun u v => v ∈ outE u }
        let A_set : Set (Fin V) := {v | ∃ a ∈ A, inEmb a = v}
        let B_set : Set (Fin V) := {v | ∃ b ∈ B, outEmb b = v}
        suffices hsep : ∀ Y : Finset (Fin V), D.IsSeparator A_set B_set ↑Y → k ≤ Y.card by
          obtain ⟨P, hP, hdisj⟩ :=
            (exists_vertexDisjoint_iff_forall_isSeparator D A_set B_set k).mpr hsep
          refine ⟨P, fun t => ?_, hdisj⟩
          obtain ⟨u, ⟨a, haA, rfl⟩, v, ⟨b, hbB, rfl⟩, hdip⟩ := hP t
          exact ⟨a, haA, b, hbB, hdip⟩
        intro Y hYsep
        by_contra hlt
        push Not at hlt
        let Y_I : Finset (Fin n) := A.filter fun a => inEmb a ∈ Y
        let Y_O : Finset (Fin n) := B.filter fun b => outEmb b ∈ Y
        let Y_M : Finset (Fin V) := Y.filter fun v => n ≤ v.val ∧ v.val < n + M
        -- `Y_I`, `Y_O`, `Y_M` map to pairwise disjoint subsets of `Y`!
        have hY_sum : Y_I.card + Y_O.card + Y_M.card ≤ Y.card := by
          let S1 := Y_I.image inEmb
          let S2 := Y_O.image outEmb
          have hS1 : S1.card = Y_I.card := Finset.card_image_of_injective _ inEmb.injective
          have hS2 : S2.card = Y_O.card := Finset.card_image_of_injective _ outEmb.injective
          have hd12 : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
            have := congrArg Fin.val hb; rw [hinEmb_val, houtEmb_val] at this; omega
          have hd12M : Disjoint (S1 ∪ S2) Y_M := by
            rw [Finset.disjoint_left]
            intro x hx12 hxM
            have hM := (Finset.mem_filter.mp hxM).2
            rcases Finset.mem_union.mp hx12 with hx1 | hx2
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1; rw [hinEmb_val] at hM; omega
            · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx2
              rw [houtEmb_val] at hM; omega
          have hsub : (S1 ∪ S2) ∪ Y_M ⊆ Y := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx12 | hxM
            · rcases Finset.mem_union.mp hx12 with hx1 | hx2
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1; exact (Finset.mem_filter.mp ha).2
              · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx2; exact (Finset.mem_filter.mp hb).2
            · exact (Finset.mem_filter.mp hxM).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd12M, Finset.card_union_of_disjoint hd12,
            hS1, hS2] at hc
          exact hc
        let A' : Finset (Fin n) := A \ Y_I
        let B' : Finset (Fin n) := B \ Y_O
        have hA'_card : A'.card = k - Y_I.card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA]
        have hB'_card : B'.card = k - Y_O.card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hB]
        let t := min A'.card B'.card
        have ht_pos : 1 ≤ t := by omega
        have ht_le_n : t ≤ n := by
          have : A'.card ≤ n := (Finset.card_le_univ _).trans (by simp)
          omega
        have hYM_lt_t : Y_M.card < t := by omega
        let jVal := Nat.log 2 t
        have hj_lt : jVal < L := by
          have := Nat.log_mono_right (b := 2) ht_le_n
          dsimp [L, jVal]; omega
        let j : Fin L := ⟨jVal, hj_lt⟩
        let r := 2 ^ j.val
        have hr_le_t : r ≤ t := Nat.pow_log_le_self 2 (by omega : t ≠ 0)
        have ht_lt_2r : t < 2 * r := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
          simpa [r, j, jVal, pow_succ', two_mul] using this
        obtain ⟨A'', hA''sub, hA''card⟩ :=
          Finset.exists_subset_card_eq (hr_le_t.trans (min_le_left _ _))
        obtain ⟨B'', hB''sub, hB''card⟩ :=
          Finset.exists_subset_card_eq (hr_le_t.trans (min_le_right _ _))
        let N_A := Finset.univ.filter fun u : Fin (4 * r) => ∃ l, fLayer j u l ∈ A''
        let N_B := Finset.univ.filter fun u : Fin (4 * r) => ∃ l, fLayer j u l ∈ B''
        have hNA : 3 * r ≤ N_A.card := hfLayer j A'' hA''card
        have hNB : 3 * r ≤ N_B.card := hfLayer j B'' hB''card
        have hinter : 2 * r ≤ (N_A ∩ N_B).card := by
          have hu := Finset.card_union_add_card_inter N_A N_B
          have hule : (N_A ∪ N_B).card ≤ 4 * r := (Finset.card_le_univ _).trans (by simp)
          omega
        -- Embed `N_A ∩ N_B` into middle vertices `Fin V` and compare with `Y_M`.
        let midV (u : Fin (4 * r)) : Fin V := ⟨n + (eM ⟨j, u⟩).val, by dsimp [V]; omega⟩
        have hmidV_inj : Function.Injective midV := fun u₁ u₂ h => by
          have hv := congrArg Fin.val h; dsimp [midV] at hv
          have heq : eM ⟨j, u₁⟩ = eM ⟨j, u₂⟩ := Fin.ext (by omega)
          have hsig := eM.injective heq
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        have hnot_sub : ¬ (N_A ∩ N_B).image midV ⊆ Y_M := by
          intro hsub
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hmidV_inj] at this
          omega
        obtain ⟨w, hw1, hwNotYM⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨u, huAB, rfl⟩ := Finset.mem_image.mp hw1
        obtain ⟨lA, haA''⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huAB).1).2
        obtain ⟨lB, hbB''⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huAB).2).2
        let a := fLayer j u lA
        let b := fLayer j u lB
        have haA' : a ∈ A' := hA''sub haA''
        have hbB' : b ∈ B' := hB''sub hbB''
        have haA : a ∈ A := (Finset.mem_sdiff.mp haA').1
        have hbB : b ∈ B := (Finset.mem_sdiff.mp hbB').1
        have haNotY : inEmb a ∉ Y := fun hmem =>
          (Finset.mem_sdiff.mp haA').2 (Finset.mem_filter.mpr ⟨haA, hmem⟩)
        have hbNotY : outEmb b ∉ Y := fun hmem =>
          (Finset.mem_sdiff.mp hbB').2 (Finset.mem_filter.mpr ⟨hbB, hmem⟩)
        have hwNotY : midV u ∉ Y := fun hmem =>
          hwNotYM (Finset.mem_filter.mpr ⟨hmem, by dsimp [midV]; omega⟩)
        -- Build the length-2 directed path `[inEmb a, midV u, outEmb b]` avoiding `Y`!
        have hsymm : eM.symm ⟨(midV u).val - n, by dsimp [midV]; omega⟩ = ⟨j, u⟩ := by
          have : (⟨(midV u).val - n, by dsimp [midV]; omega⟩ : Fin M) = eM ⟨j, u⟩ :=
            Fin.ext (by dsimp [midV]; omega)
          rw [this, Equiv.symm_apply_apply]
        have he1 : midV u ∈ outE (inEmb a) := by
          dsimp only [outE]
          have ha_lt : (inEmb a).val < n := a.isLt
          rw [dite_eq_left ha_lt]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp [midV]; omega, ?_⟩⟩
          rw [hsymm]
          exact Finset.mem_image.mpr ⟨lA, Finset.mem_univ _, Fin.ext rfl⟩
        have he2 : outEmb b ∈ outE (midV u) := by
          dsimp only [outE]
          rw [dite_eq_right (by dsimp [midV]; omega), dite_eq_left (by dsimp [midV]; omega)]
          refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
          rw [hsymm]
          exact Finset.mem_image.mpr ⟨lB, Finset.mem_univ _, rfl⟩
        have hdip : D.IsDipath (inEmb a) (outEmb b) [inEmb a, midV u, outEmb b] := by
          refine ⟨?_, rfl, rfl, ?_⟩
          · rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, List.nodup_singleton _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              refine ⟨fun h => ?_, fun h => ?_⟩
              · have hv := congrArg Fin.val h; rw [hinEmb_val] at hv; dsimp [midV] at hv; omega
              · have hv := congrArg Fin.val h; rw [hinEmb_val, houtEmb_val] at hv; omega
            · rw [List.mem_singleton]
              intro h; have hv := congrArg Fin.val h; rw [houtEmb_val] at hv; dsimp [midV] at hv
              omega
          · rw [List.isChain_cons_cons, List.isChain_cons_cons]
            exact ⟨he1, he2, List.isChain_singleton _⟩
        obtain ⟨z, hzMem, hzY⟩ := hYsep ⟨a, haA, rfl⟩ ⟨b, hbB, rfl⟩
          [inEmb a, midV u, outEmb b] hdip
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzMem
        rcases hzMem with rfl | rfl | rfl
        · exact haNotY hzY
        · exact hwNotY hzY
        · exact hbNotY hzY }
  refine ⟨G, ?_, ?_⟩
  · -- Depth bound: `G.depth ≤ 2` (inputs have depth 0, middle have depth ≤ 1, outputs ≤ 2).
    rw [Superconcentrator.depth_le_iff]
    have hdep0 : ∀ u : Fin V, u.val < n → G.vertexDepth u = 0 := by
      intro u hu
      rw [Superconcentrator.vertexDepth_eq]
      have hemp : (Finset.univ.filter fun w => u ∈ G.outEdges w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hw
        exact G.inputs_indeg_zero ⟨u.val, hu⟩ w hw
      simp [hemp]
    have hdep1 : ∀ u : Fin V, u.val < n + M → G.vertexDepth u ≤ 1 := by
      intro u hu
      by_cases h1 : u.val < n
      · rw [hdep0 u h1]; omega
      · rw [Superconcentrator.vertexDepth_eq]
        refine Finset.sup_le fun w _ => ?_
        have hw : u ∈ outE w.val := (Finset.mem_filter.mp w.property).2
        have hw_lt : w.val.val < n := by
          by_contra hge
          dsimp only [outE] at hw
          rw [dite_eq_right hge] at hw
          by_cases hm : w.val.val < n + M
          · rw [dite_eq_left hm] at hw
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
            have := congrArg Fin.val hj; dsimp at this; omega
          · rw [dite_eq_right hm] at hw; exact Finset.notMem_empty _ hw
        rw [hdep0 w.val hw_lt]
    intro v
    by_cases hv : v.val < n + M
    · exact (hdep1 v hv).trans (by decide)
    · rw [Superconcentrator.vertexDepth_eq]
      refine Finset.sup_le fun w _ => ?_
      have hw : v ∈ outE w.val := (Finset.mem_filter.mp w.property).2
      have hw_lt : w.val.val < n + M := by
        by_contra hge
        dsimp only [outE] at hw
        rw [dite_eq_right (by omega), dite_eq_right hge] at hw
        exact Finset.notMem_empty _ hw
      have := hdep1 w.val hw_lt
      omega
  · -- Edge count bound: `G.edgeCount = 2 * ∑ m : M_type, (nbrs m).card ≤ 80 * n * (log₂ n + 2)²`!
    rw [Superconcentrator.edgeCount_eq]
    -- Partition `Fin V` into inputs `I_set` (`< n`), middle `M_set`, outputs (`≥ n + M`).
    let I_set : Finset (Fin V) := Finset.univ.filter fun u => u.val < n
    let M_set : Finset (Fin V) := Finset.univ.filter fun u => n ≤ u.val ∧ u.val < n + M
    have hdisj : Disjoint I_set M_set := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
    have hsum_split : (∑ u : Fin V, (outE u).card) =
        (∑ u ∈ I_set, (outE u).card) + (∑ u ∈ M_set, (outE u).card) := by
      rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ _)]
      intro u _ hnot
      have h1 : ¬ u.val < n := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
      have h2 : ¬ u.val < n + M := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by omega, h⟩))
      dsimp only [outE]; rw [dite_eq_right h1, dite_eq_right h2, Finset.card_empty]
    have hsum_M : (∑ u ∈ M_set, (outE u).card) = ∑ m : M_type, (nbrs m).card := by
      refine Finset.sum_bij (fun u hu => eM.symm ⟨u.val - n, by
          have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val (eM.symm.injective h)
        exact Fin.ext (by dsimp at hv; omega)
      · intro m _
        refine ⟨⟨n + (eM m).val, by dsimp [V]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        have : (⟨n + (eM m).val - n, by omega⟩ : Fin M) = eM m := Fin.ext (by simp)
        rw [this, Equiv.symm_apply_apply]
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        dsimp only [outE]
        rw [dite_eq_right (by omega), dite_eq_left hu'.2]
        exact Finset.card_image_of_injective _ fun j₁ j₂ h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hsum_I : (∑ u ∈ I_set, (outE u).card) = ∑ m : M_type, (nbrs m).card := by
      have hI_eq : ∑ u ∈ I_set, (outE u).card =
          ∑ i : Fin n, (Finset.univ.filter fun m : M_type => i ∈ nbrs m).card := by
        refine Finset.sum_bij (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; exact Fin.ext this)
          (fun i _ => ⟨inEmb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          (fun u hu => ?_)
        have hlt : u.val < n := (Finset.mem_filter.mp hu).2
        dsimp only [outE]
        rw [dite_eq_left hlt]
        refine Finset.card_bij (fun v hv => eM.symm ⟨v.val - n, by
            have := ((Finset.mem_filter.mp hv).2).1; omega⟩) ?_ ?_ ?_
        · intro v hv
          obtain ⟨⟨h1, h2⟩, hmem⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        · intro a ha b hb h
          have ha' := ((Finset.mem_filter.mp ha).2).1
          have hb' := ((Finset.mem_filter.mp hb).2).1
          have hv := congrArg Fin.val (eM.symm.injective h)
          exact Fin.ext (by dsimp at hv; omega)
        · intro m hm
          have hmem : (⟨u.val, hlt⟩ : Fin n) ∈ nbrs m := (Finset.mem_filter.mp hm).2
          refine ⟨⟨n + (eM m).val, by dsimp [V]; omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨by dsimp; omega, ?_⟩⟩, ?_⟩
          · have : (⟨n + (eM m).val - n, by omega⟩ : Fin M) = eM m := Fin.ext (by simp)
            rwa [this, Equiv.symm_apply_apply]
          · have : (⟨n + (eM m).val - n, by omega⟩ : Fin M) = eM m := Fin.ext (by simp)
            rw [this, Equiv.symm_apply_apply]
      rw [hI_eq]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext i; simp
    have hsum_bound : (∑ m : M_type, (nbrs m).card) ≤ 8 * L * (L + 4) * n := by
      calc (∑ m : M_type, (nbrs m).card)
          ≤ ∑ m : M_type, d_of m.1 := Finset.sum_le_sum fun m _ => hnbrs_card m
        _ = ∑ j : Fin L, ∑ _u : Fin (4 * 2 ^ j.val), d_of j := Fintype.sum_sigma _
        _ = ∑ j : Fin L, (4 * 2 ^ j.val) * d_of j := by simp
        _ ≤ ∑ _j : Fin L, (8 * (L + 4) * n) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : 2 ^ j.val * (n / (2 ^ j.val) + 1) ≤ 2 * n := by
              have hdm := Nat.div_mul_le_self n (2 ^ j.val)
              have hle := hr_le j
              have : 2 ^ j.val * (n / 2 ^ j.val + 1) = n / 2 ^ j.val * 2 ^ j.val + 2 ^ j.val := by
                ring
              omega
            have h2 : 4 * 2 ^ j.val * d_of j =
                4 * (L + 4) * (2 ^ j.val * (n / 2 ^ j.val + 1)) := by dsimp [d_of]; ring
            nlinarith
        _ = 8 * L * (L + 4) * n := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
    change ∑ u : Fin V, (outE u).card ≤ _
    rw [hsum_split, hsum_I, hsum_M]
    have hL_bound : 16 * L * (L + 4) ≤ 80 * (Nat.log 2 n + 2) ^ 2 := by
      have : L = Nat.log 2 n + 1 := rfl
      nlinarith
    calc (∑ m : M_type, (nbrs m).card) + ∑ m : M_type, (nbrs m).card
        ≤ 8 * L * (L + 4) * n + 8 * L * (L + 4) * n := Nat.add_le_add hsum_bound hsum_bound
      _ = 16 * L * (L + 4) * n := by ring
      _ ≤ 80 * (Nat.log 2 n + 2) ^ 2 * n := Nat.mul_le_mul_right n hL_bound
      _ = 80 * n * (Nat.log 2 n + 2) ^ 2 := by ring

end DepthTwoSuperconcentrator


end Cslib.Digraph
