/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Combinatorial Rotation Systems, Euler Genus, Platonic Maps, Heawood, and Grinberg

Strictly computable (`0` `noncomputable` public declarations), zero-`Real`, zero-`Complex`, and
zero-topology development of orientable combinatorial map theory on polymorphic finite simple graphs
`SimpleGraph V`:

1. **Euler–Heffter–Edmonds (1752/1891/1960) rotation systems and Euler genus:**
   Computable permutation orbits (`permOrbitFinset`, `permOrbitCount`), graph components
   (`compFinset`, `graphCompCount`), rotation systems over Mathlib's `SimpleGraph.Dart`
   (`GraphRotationSystem`), face orbits (`faceNext`, `dartFaceSet`, `faceCount`), and Euler genus
   (`eulerGenus`), together with the unconditional Euler–Poincaré identity
   `V + F + 2 g = E + 2 c` and single-edge deletion trichotomy (`deleteEdgeRot`,
   `euler_poincare_and_deleteEdge_laws`).
2. **Planar and bounded-genus sparsity, `K_5`/`K_{3,3}`/`K_7`, and the five Platonic solids:**
   Planar edge bound `E ≤ 3 V - 6` (with triangulation equality `iff`), triangle-free bound
   `E ≤ 2 V - 4`, minimum-degree `≤ 5` bound, connected genus-`g` bound `E ≤ 3 V + 6 (g - 1)`,
   nonplanarity of Kuratowski's graphs `K_5` and `K_{3,3}` (Kuratowski 1930) and exact minimal
   toroidal genus `1` of `K_5`, `K_{3,3}`, and
   `K_7` (Heffter 1891), and the complete Schläfli classification (`iff`) and realizations of all
   five Platonic spherical maps.
3. **Heawood's (1890) coloring theorems and Grinberg's (1968) Hamiltonian obstruction:**
   Pure rotation-system proof of Heawood's Planar Five-Color Theorem (`IsCombPlanar G →
   G.Colorable 5`), the all-genus `heawoodNumber g` map-coloring theorem (sharp on toroidal `K_7`),
   Grinberg's planar Hamiltonian face-partition identity, and the `46`-vertex `3`-connected cubic
   planar non-Hamiltonian Grinberg graph.

This module works natively on polymorphic finite `SimpleGraph V`, complementing the listed-graph
complexity module `CslibFrontier/Computability/Complexity/Problems/Graph/RotationSystem.lean`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators

universe u

/-- Computable decidability of adjacency in Mathlib's `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-! ### 1. Computable permutation orbits, graph invariants, rotation systems, & Euler genus -/

/-- Computable orbit of `x` under a permutation `σ : Equiv.Perm α` on a finite decidable type. -/
@[expose] def permOrbitFinset {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : Finset α :=
  (Finset.univ : Finset (Fin (Fintype.card α))).image fun k => σ^[k.val] x

/-- Computable number of disjoint cycle orbits of `σ : Equiv.Perm α` (`0` when `α` is empty). -/
@[expose] def permOrbitCount {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℕ :=
  ((Finset.univ : Finset α).image (permOrbitFinset σ)).card

/-- Iterated closed neighborhood of `u` in `G` after `k` steps (`reachBall G u 0 = {u}`). -/
@[expose] def reachBall {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ → Finset V
  | 0 => {u}
  | k + 1 =>
      let S := reachBall G u k
      S ∪ Finset.univ.filter fun v => ∃ w ∈ S, G.Adj w v

/-- Computable connected component of `u` in a finite simple graph `G`. -/
@[expose] def compFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  reachBall G u (Fintype.card V)

/-- Computable connected-component count `graphCompCount G` (`0` on empty `V`, `1` iff
`G.Connected`). -/
@[expose] def graphCompCount {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset V).image (compFinset G)).card

/-- Computable count of isolated (degree-`0`) vertices of `G`. -/
@[expose] def isoCount {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w).card

/-- Heffter–Edmonds orientable combinatorial rotation system on a finite simple graph `G`: a
tail-preserving permutation `rot` acting as a single cycle on the outgoing darts of every
non-isolated vertex. -/
structure GraphRotationSystem {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Cyclic vertex rotation permutation acting on outgoing darts at each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- Each dart retains its source vertex under `rot`. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- All outgoing darts from the same vertex lie in a single `rot`-orbit. -/
  rot_single_orbit : ∀ d₁ d₂ : G.Dart,
    d₁.fst = d₂.fst → d₂ ∈ permOrbitFinset rot d₁

/-- Computable face-boundary successor permutation `faceNext R = R.rot ∘ SimpleGraph.Dart.symm`. -/
@[expose] def faceNext {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) : Equiv.Perm G.Dart :=
  (SimpleGraph.Dart.symm_involutive.toPerm _).trans R.rot

/-- Computable finset of dart-face boundary orbits of `R`. -/
@[expose] def dartFaceSet {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) : Finset (Finset G.Dart) :=
  (Finset.univ : Finset G.Dart).image (permOrbitFinset (faceNext R))

/-- Computable total face count `faceCount R` across all connected components of `G`. -/
@[expose] def faceCount {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) : ℕ :=
  permOrbitCount (faceNext R) + isoCount G

/-- Computable orientable Euler genus `eulerGenus R` satisfying
`V + F + 2 * eulerGenus R = E + 2 * c` identically on every finite simple graph. -/
@[expose] def eulerGenus {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) : ℕ :=
  (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) / 2

/-! #### Permutation orbit algebra and splicing -/

section PermOrbits

private lemma perm_iterate_sub_eq_self {α : Type u} (σ : Equiv.Perm α) {x : α} {a b : ℕ}
    (hab : a ≤ b) (heq : σ^[a] x = σ^[b] x) : σ^[b - a] x = x := by
  apply σ.injective.iterate a
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab]
  exact heq.symm

private lemma mem_permOrbitFinset_iff {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    y ∈ permOrbitFinset σ x ↔ ∃ k : ℕ, σ^[k] x = y := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, -, hk⟩
    exact ⟨k.val, hk⟩
  · intro hex
    let m := Nat.find hex
    have hm : σ^[m] x = y := Nat.find_spec hex
    have hm_lt : m < Fintype.card α := by
      by_contra hge
      have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
        rw [Fintype.card_fin]; exact Nat.lt_succ_self _
      obtain ⟨i, j, hij, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) => σ^[k.val] x) hcard
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hstep : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card α ∧ σ^[d] x = x := by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact ⟨j.val - i.val, by omega, by omega,
            perm_iterate_sub_eq_self σ (by omega) hfeq⟩
        · exact ⟨i.val - j.val, by omega, by omega,
            perm_iterate_sub_eq_self σ (by omega) hfeq.symm⟩
      obtain ⟨d, hd_pos, hd_le, hxd⟩ := hstep
      have hlt_m : m - d < m := by omega
      have hmd : σ^[m - d] x = y := by
        calc σ^[m - d] x = σ^[m - d] (σ^[d] x) := by rw [hxd]
          _ = σ^[m - d + d] x := (Function.iterate_add_apply σ (m - d) d x).symm
          _ = σ^[m] x := by rw [Nat.sub_add_cancel (by omega)]
          _ = y := hm
      exact Nat.find_min hex hlt_m hmd
    exact Finset.mem_image.mpr ⟨⟨m, hm_lt⟩, Finset.mem_univ _, hm⟩

private lemma mem_permOrbitFinset_self {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : x ∈ permOrbitFinset σ x :=
  (mem_permOrbitFinset_iff σ x x).mpr ⟨0, rfl⟩

private lemma permOrbitFinset_symm {α : Type u} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (h : y ∈ permOrbitFinset σ x) :
    x ∈ permOrbitFinset σ y := by
  obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff σ x y).mp h
  obtain ⟨p, hp_pos, hxp⟩ := σ.injective.mem_periodicPts x
  change σ^[p] x = x at hxp
  have hmul : σ^[p * (k + 1)] x = x := by
    rw [Function.iterate_mul]
    have hfix : ∀ n : ℕ, (σ^[p])^[n] x = x := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hxp]
    exact hfix (k + 1)
  have hle : k ≤ p * (k + 1) := by nlinarith
  refine (mem_permOrbitFinset_iff σ y x).mpr ⟨p * (k + 1) - k, ?_⟩
  rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul]

private lemma permOrbitFinset_trans {α : Type u} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y z : α}
    (hxy : y ∈ permOrbitFinset σ x) (hyz : z ∈ permOrbitFinset σ y) :
    z ∈ permOrbitFinset σ x := by
  obtain ⟨k₁, hk₁⟩ := (mem_permOrbitFinset_iff σ x y).mp hxy
  obtain ⟨k₂, hk₂⟩ := (mem_permOrbitFinset_iff σ y z).mp hyz
  exact (mem_permOrbitFinset_iff σ x z).mpr
    ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩

private lemma permOrbitFinset_eq_of_mem {α : Type u} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (h : y ∈ permOrbitFinset σ x) :
    permOrbitFinset σ y = permOrbitFinset σ x := by
  ext z
  exact ⟨fun hz => permOrbitFinset_trans h hz,
    fun hz => permOrbitFinset_trans (permOrbitFinset_symm h) hz⟩

private lemma permOrbitFinset_disjoint_of_notMem {α : Type u} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (h : y ∉ permOrbitFinset σ x) :
    Disjoint (permOrbitFinset σ x) (permOrbitFinset σ y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h (permOrbitFinset_trans hzx (permOrbitFinset_symm hzy))

private lemma sum_card_permOrbitFinset_eq_card {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∑ O ∈ (Finset.univ : Finset α).image (permOrbitFinset σ), O.card = Fintype.card α := by
  have hdisj :
      ((Finset.univ : Finset α).image (permOrbitFinset σ) :
        Set (Finset α)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, -, rfl⟩
    refine permOrbitFinset_disjoint_of_notMem fun hmem => hne ?_
    exact (permOrbitFinset_eq_of_mem hmem).symm
  have hsum_id : (∑ O ∈ (Finset.univ : Finset α).image (permOrbitFinset σ), O.card) =
      ∑ O ∈ (Finset.univ : Finset α).image (permOrbitFinset σ), (id O).card := rfl
  rw [hsum_id, ← Finset.card_biUnion hdisj]
  have hunion :
      ((Finset.univ : Finset α).image (permOrbitFinset σ)).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨permOrbitFinset σ x, ⟨x, rfl⟩, mem_permOrbitFinset_self σ x⟩
  rw [hunion, Finset.card_univ]

private lemma permOrbitFinset_map_of_comm {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β) (f : α → β)
    (hcomm : ∀ a, τ (f a) = f (σ a)) (a : α) :
    permOrbitFinset τ (f a) = (permOrbitFinset σ a).image f := by
  have hiter : ∀ k : ℕ, τ^[k] (f a) = f (σ^[k] a) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hcomm, Function.iterate_succ_apply']
  ext y
  rw [mem_permOrbitFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    rw [hiter] at hk
    exact ⟨σ^[k] a, (mem_permOrbitFinset_iff σ a _).mpr ⟨k, rfl⟩, hk⟩
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff σ a a').mp ha'
    exact ⟨k, hiter k⟩

private lemma permOrbitFinset_permCongr {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    permOrbitFinset (e.permCongr σ) (e x) = (permOrbitFinset σ x).image e :=
  permOrbitFinset_map_of_comm σ (e.permCongr σ) e
    (fun a => by simp [Equiv.permCongr_apply]) x

private lemma permOrbitCount_permCongr {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    permOrbitCount (e.permCongr σ) = permOrbitCount σ := by
  unfold permOrbitCount
  have himg : (Finset.univ : Finset β).image (permOrbitFinset (e.permCongr σ)) =
      ((Finset.univ : Finset α).image (permOrbitFinset σ)).image (Finset.image e) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨permOrbitFinset σ (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      rw [← permOrbitFinset_permCongr e σ (e.symm y), e.apply_symm_apply]
    · rintro ⟨O₀, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, permOrbitFinset_permCongr e σ x⟩
  rw [himg, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

private lemma permOrbitFinset_mul_swap_eq_union {α : Type u} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) {a b : α} (hnot : b ∉ permOrbitFinset τ a) :
    permOrbitFinset (τ * Equiv.swap a b) a = permOrbitFinset τ a ∪ permOrbitFinset τ b := by
  let τ' := τ * Equiv.swap a b
  have hab : a ≠ b := fun h => hnot (h ▸ mem_permOrbitFinset_self τ a)
  have hnot_rev : a ∉ permOrbitFinset τ b := fun h => hnot (permOrbitFinset_symm h)
  have hclosed : ∀ x ∈ permOrbitFinset τ a ∪ permOrbitFinset τ b,
      τ' x ∈ permOrbitFinset τ a ∪ permOrbitFinset τ b := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      have h1 : τ' x = τ b := by simp [τ']
      rw [h1]
      exact Finset.mem_union_right _ ((mem_permOrbitFinset_iff τ b (τ b)).mpr ⟨1, rfl⟩)
    · by_cases hxb : x = b
      · subst hxb
        have h1 : τ' x = τ a := by simp [τ']
        rw [h1]
        exact Finset.mem_union_left _ ((mem_permOrbitFinset_iff τ a (τ a)).mpr ⟨1, rfl⟩)
      · have h1 : τ' x = τ x := by simp [τ', Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [h1]
        rcases Finset.mem_union.mp hx with hxa' | hxb'
        · exact Finset.mem_union_left _
            (permOrbitFinset_trans hxa' ((mem_permOrbitFinset_iff τ x (τ x)).mpr ⟨1, rfl⟩))
        · exact Finset.mem_union_right _
            (permOrbitFinset_trans hxb' ((mem_permOrbitFinset_iff τ x (τ x)).mpr ⟨1, rfl⟩))
  have hsub_side : ∀ {u v : α}, v ∉ permOrbitFinset τ u →
      permOrbitFinset τ v ⊆ permOrbitFinset (τ * Equiv.swap u v) u := by
    intro u v hvu
    let ψ := τ * Equiv.swap u v
    have huv : u ≠ v := fun h => hvu (h ▸ mem_permOrbitFinset_self τ u)
    have hvu' : u ∉ permOrbitFinset τ v := fun h => hvu (permOrbitFinset_symm h)
    have hex_p : ∃ p : ℕ, 0 < p ∧ τ^[p] v = v := τ.injective.mem_periodicPts v
    let p := Nat.find hex_p
    have hp_spec : 0 < p ∧ τ^[p] v = v := Nat.find_spec hex_p
    have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ p → ψ^[j] u = τ^[j] v := by
      intro j hj1 hjp
      induction j with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp [ψ]
        · have hk_eq := ih hk_pos (by omega)
          have hne_u : τ^[k] v ≠ u := fun heq =>
            hvu' ((mem_permOrbitFinset_iff τ v u).mpr ⟨k, heq⟩)
          have hne_v : τ^[k] v ≠ v := fun heq =>
            Nat.find_min hex_p (by omega : k < p) ⟨hk_pos, heq⟩
          rw [Function.iterate_succ_apply', hk_eq, Function.iterate_succ_apply']
          simp [ψ, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
    intro z hz
    obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff τ v z).mp hz
    have hmod_eq : ∀ n : ℕ, τ^[n] v = τ^[n % p] v := by
      intro n
      have hdiv := (Nat.div_add_mod n p).symm
      have hfix : ∀ q : ℕ, τ^[p * q] v = v := by
        intro q; induction q with
        | zero => rfl
        | succ q ihq =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hp_spec.right]
      calc τ^[n] v = τ^[n % p + p * (n / p)] v := by rw [add_comm, ← hdiv]
        _ = τ^[n % p] (τ^[p * (n / p)] v) := Function.iterate_add_apply τ (n % p) (p * (n / p)) v
        _ = τ^[n % p] v := by rw [hfix]
    rw [hmod_eq k]
    by_cases hr0 : k % p = 0
    · rw [hr0, Function.iterate_zero_apply]
      exact (mem_permOrbitFinset_iff ψ u v).mpr
        ⟨p, (hiter p hp_spec.left le_rfl).trans hp_spec.right⟩
    · have hpos : 1 ≤ k % p := by omega
      have hlt : k % p < p := Nat.mod_lt k hp_spec.left
      exact (mem_permOrbitFinset_iff ψ u _).mpr ⟨k % p, hiter (k % p) hpos (le_of_lt hlt)⟩
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff τ' a z).mp hz
    clear hz
    induction k with
    | zero => exact Finset.mem_union_left _ (mem_permOrbitFinset_self τ a)
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  · intro z hz
    rcases Finset.mem_union.mp hz with hza | hzb
    · have hb_in : b ∈ permOrbitFinset τ' a := hsub_side hnot (mem_permOrbitFinset_self τ b)
      rw [← permOrbitFinset_eq_of_mem hb_in]
      have hsw : τ * Equiv.swap b a = τ' := by simp [τ', Equiv.swap_comm]
      rw [← hsw]
      exact hsub_side hnot_rev hza
    · exact hsub_side hnot hzb

private lemma permOrbitFinset_mul_swap_of_notMem_both {α : Type u} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) {a b z : α}
    (ha : z ∉ permOrbitFinset τ a) (hb : z ∉ permOrbitFinset τ b) :
    permOrbitFinset (τ * Equiv.swap a b) z = permOrbitFinset τ z := by
  have hiter : ∀ k : ℕ, (τ * Equiv.swap a b)^[k] z = τ^[k] z := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hna : τ^[k] z ≠ a := fun h =>
        ha (permOrbitFinset_symm ((mem_permOrbitFinset_iff τ z a).mpr ⟨k, h⟩))
      have hnb : τ^[k] z ≠ b := fun h =>
        hb (permOrbitFinset_symm ((mem_permOrbitFinset_iff τ z b).mpr ⟨k, h⟩))
      simp [Equiv.swap_apply_of_ne_of_ne hna hnb]
  ext w
  simp only [mem_permOrbitFinset_iff, hiter]

private lemma permOrbitCount_mul_swap_of_notMem {α : Type u} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) {a b : α} (hnot : b ∉ permOrbitFinset τ a) :
    permOrbitCount (τ * Equiv.swap a b) + 1 = permOrbitCount τ := by
  let τ' := τ * Equiv.swap a b
  let S := (Finset.univ : Finset α).image (permOrbitFinset τ)
  let S' := (Finset.univ : Finset α).image (permOrbitFinset τ')
  let Oa := permOrbitFinset τ a
  let Ob := permOrbitFinset τ b
  have hOa_mem : Oa ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hOb_mem : Ob ∈ S := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hOa_ne_Ob : Oa ≠ Ob := fun h => by
    have hb_in : b ∈ Oa := h ▸ mem_permOrbitFinset_self τ b
    exact hnot hb_in
  have hOb_mem_erase : Ob ∈ S.erase Oa := Finset.mem_erase.mpr ⟨hOa_ne_Ob.symm, hOb_mem⟩
  have hmerge : permOrbitFinset τ' a = Oa ∪ Ob := permOrbitFinset_mul_swap_eq_union τ hnot
  have hnot_mem_rest : Oa ∪ Ob ∉ (S.erase Oa).erase Ob := by
    intro hmem
    have h1 := Finset.mem_erase.mp hmem
    have h2 := Finset.mem_erase.mp h1.right
    rcases Finset.mem_image.mp h2.right with ⟨z, -, hz⟩
    have ha_in : a ∈ permOrbitFinset τ z :=
      hz.symm ▸ Finset.mem_union_left _ (mem_permOrbitFinset_self τ a)
    exact h2.left (hz.symm ▸ (permOrbitFinset_eq_of_mem ha_in).symm)
  have hS'_eq : S' = insert (Oa ∪ Ob) ((S.erase Oa).erase Ob) := by
    ext O
    simp only [S', Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, S]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hza : z ∈ Oa
      · left
        have hz' : z ∈ permOrbitFinset τ' a := hmerge ▸ Finset.mem_union_left _ hza
        rw [permOrbitFinset_eq_of_mem hz', hmerge]
      · by_cases hzb : z ∈ Ob
        · left
          have hz' : z ∈ permOrbitFinset τ' a := hmerge ▸ Finset.mem_union_right _ hzb
          rw [permOrbitFinset_eq_of_mem hz', hmerge]
        · right
          rw [permOrbitFinset_mul_swap_of_notMem_both τ hza hzb]
          refine ⟨fun heq => hzb (heq ▸ mem_permOrbitFinset_self τ z),
            fun heq => hza (heq ▸ mem_permOrbitFinset_self τ z), z, rfl⟩
    · rintro (rfl | ⟨hne_b, hne_a, z, rfl⟩)
      · exact ⟨a, hmerge⟩
      · have hza : z ∉ Oa := fun h => hne_a (permOrbitFinset_eq_of_mem h)
        have hzb : z ∉ Ob := fun h => hne_b (permOrbitFinset_eq_of_mem h)
        exact ⟨z, permOrbitFinset_mul_swap_of_notMem_both τ hza hzb⟩
  change S'.card + 1 = S.card
  rw [hS'_eq, Finset.card_insert_of_notMem hnot_mem_rest,
    Finset.card_erase_of_mem hOb_mem_erase, Finset.card_erase_of_mem hOa_mem]
  have hge2 : 2 ≤ S.card := by
    have hsub : ({Oa, Ob} : Finset (Finset α)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hOa_mem
      · rw [Finset.mem_singleton.mp hx]; exact hOb_mem
    have hcard2 : ({Oa, Ob} : Finset (Finset α)).card = 2 :=
      Finset.card_pair hOa_ne_Ob
    exact hcard2 ▸ Finset.card_le_card hsub
  omega

private lemma permOrbitCount_mul_swap_of_mem {α : Type u} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hmem : b ∈ permOrbitFinset τ a) :
    permOrbitCount (τ * Equiv.swap a b) = permOrbitCount τ + 1 := by
  let τ' := τ * Equiv.swap a b
  have hex_k : ∃ k : ℕ, 0 < k ∧ τ^[k] a = b := by
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff τ a b).mp hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact absurd hk hab
    · exact ⟨k, hk_pos, hk⟩
  let k₁ := Nat.find hex_k
  have hk₁ : 0 < k₁ ∧ τ^[k₁] a = b := Nat.find_spec hex_k
  have hne_a : ∀ j : ℕ, 1 ≤ j → j < k₁ → τ^[j] a ≠ a := by
    intro j hj1 hjk heq
    have hlt : k₁ - j < k₁ := by omega
    have hstep : τ^[k₁ - j] a = b := by
      calc τ^[k₁ - j] a = τ^[k₁ - j] (τ^[j] a) := by rw [heq]
        _ = τ^[k₁ - j + j] a := (Function.iterate_add_apply τ (k₁ - j) j a).symm
        _ = τ^[k₁] a := by rw [Nat.sub_add_cancel (le_of_lt hjk)]
        _ = b := hk₁.right
    exact Nat.find_min hex_k hlt ⟨by omega, hstep⟩
  have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ k₁ → τ'^[j] b = τ^[j] a := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [τ']
      · have hm_eq := ih hm_pos (by omega)
        have hma : τ^[m] a ≠ a := hne_a m hm_pos (by omega)
        have hmb : τ^[m] a ≠ b := fun heq => Nat.find_min hex_k (by omega) ⟨hm_pos, heq⟩
        rw [Function.iterate_succ_apply', hm_eq, Function.iterate_succ_apply']
        simp [τ', Equiv.swap_apply_of_ne_of_ne hma hmb]
  have hper : τ'^[k₁] b = b := (hiter k₁ hk₁.left le_rfl).trans hk₁.right
  have ha_not : a ∉ permOrbitFinset τ' b := by
    intro h
    obtain ⟨m, hm⟩ := (mem_permOrbitFinset_iff τ' b a).mp h
    have hmod : τ'^[m] b = τ'^[m % k₁] b := by
      have hdiv := (Nat.div_add_mod m k₁).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      have hfix : ∀ q : ℕ, τ'^[k₁ * q] b = b := by
        intro q; induction q with
        | zero => rfl
        | succ q ihq =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hper]
      rw [hfix]
    rw [hmod] at hm
    by_cases hr0 : m % k₁ = 0
    · rw [hr0, Function.iterate_zero_apply] at hm
      exact hab hm.symm
    · have hr1 : 1 ≤ m % k₁ := by omega
      have hrlt : m % k₁ < k₁ := Nat.mod_lt m hk₁.left
      rw [hiter (m % k₁) hr1 (le_of_lt hrlt)] at hm
      exact hne_a (m % k₁) hr1 hrlt hm
  have hback := permOrbitCount_mul_swap_of_notMem τ' (a := b) (b := a) ha_not
  have hprod : τ' * Equiv.swap b a = τ := by
    ext x; simp [τ', Equiv.swap_comm]
  rw [hprod] at hback
  exact hback.symm

/-- Splicing a single element `x` out of a permutation `ψ`: fixes `x`, maps `ψ⁻¹ x ↦ ψ x`, and
leaves all other values unchanged. -/
private def splicePerm {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α) (x : α) : Equiv.Perm α :=
  Equiv.swap x (ψ x) * ψ

private lemma splicePerm_self {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α) (x : α) :
    splicePerm ψ x x = x := by
  simp [splicePerm]

private lemma splicePerm_ne_self {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α) {x y : α}
    (hy : y ≠ x) : splicePerm ψ x y ≠ x := by
  intro h
  have h1 := (splicePerm ψ x).injective (h.trans (splicePerm_self ψ x).symm)
  exact hy h1

private lemma splicePerm_apply_of_ne {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α) {x y : α}
    (hy : y ≠ x) : splicePerm ψ x y = if ψ y = x then ψ x else ψ y := by
  by_cases hψy : ψ y = x
  · simp [splicePerm, hψy]
  · have hne : ψ y ≠ ψ x := fun h => hy (ψ.injective h)
    simp [splicePerm, hψy, Equiv.swap_apply_of_ne_of_ne hψy hne]

/-- Restriction of `splicePerm ψ x` to the subtype `{y : α // y ≠ x}`. -/
private def spliceRestrict {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α) (x : α) :
    Equiv.Perm {y : α // y ≠ x} where
  toFun y := ⟨splicePerm ψ x y.val, splicePerm_ne_self ψ y.property⟩
  invFun y := ⟨(splicePerm ψ x).symm y.val, fun h => by
    have h1 := congrArg (splicePerm ψ x) h
    rw [Equiv.apply_symm_apply, splicePerm_self] at h1
    exact y.property h1⟩
  left_inv y := Subtype.ext ((splicePerm ψ x).symm_apply_apply y.val)
  right_inv y := Subtype.ext ((splicePerm ψ x).apply_symm_apply y.val)

/-- Two-step splice restriction removing distinct elements `a` and `b` in order. -/
private def spliceTwoRestrict {α : Type u} [DecidableEq α] (ψ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) :
    Equiv.Perm {w : {z : α // z ≠ a} // w ≠ ⟨b, hab.symm⟩} :=
  spliceRestrict (spliceRestrict ψ a) ⟨b, hab.symm⟩

private lemma permOrbitFinset_spliceRestrict {α : Type u} [Fintype α] [DecidableEq α]
    (ψ : Equiv.Perm α) (x : α) (z : {y : α // y ≠ x}) :
    (permOrbitFinset (spliceRestrict ψ x) z).image Subtype.val =
      (permOrbitFinset ψ z.val).erase x := by
  have hval : ∀ k : ℕ, ((spliceRestrict ψ x)^[k] z).val = (splicePerm ψ x)^[k] z.val := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  ext w
  rw [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, ?_⟩
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff (spliceRestrict ψ x) z u).mp hu
    have hk' : (splicePerm ψ x)^[k] z.val = u.val := by
      rw [← hval k, hk]
    rw [← hk']
    clear hk hk' hu u
    induction k with
    | zero => exact mem_permOrbitFinset_self ψ z.val
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hne : (splicePerm ψ x)^[k] z.val ≠ x := by
        rw [← hval k]; exact ((spliceRestrict ψ x)^[k] z).property
      rw [splicePerm_apply_of_ne ψ hne]
      split_ifs with hhit
      · exact permOrbitFinset_trans ih
          (permOrbitFinset_trans ((mem_permOrbitFinset_iff ψ _ x).mpr ⟨1, hhit⟩)
            ((mem_permOrbitFinset_iff ψ x (ψ x)).mpr ⟨1, rfl⟩))
      · exact permOrbitFinset_trans ih ((mem_permOrbitFinset_iff ψ _ _).mpr ⟨1, rfl⟩)
  · rintro ⟨hwx, hmem⟩
    refine ⟨⟨w, hwx⟩, ?_, rfl⟩
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff ψ z.val w).mp hmem
    suffices h : ∀ n : ℕ, ∀ y : {y : α // y ≠ x}, ψ^[n] y.val ≠ x →
        ∃ m : ℕ, (splicePerm ψ x)^[m] y.val = ψ^[n] y.val by
      obtain ⟨m, hm⟩ := h k z (hk.symm ▸ hwx)
      refine (mem_permOrbitFinset_iff (spliceRestrict ψ x) z ⟨w, hwx⟩).mpr ⟨m, ?_⟩
      exact Subtype.ext ((hval m).trans (hm.trans hk))
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hne
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact ⟨0, rfl⟩
      · by_cases hy1 : ψ y.val = x
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            have hn1 : n = 1 := by omega
            subst hn1; exact hne hy1
          have hψx_ne : ψ x ≠ x := fun h => y.property (ψ.injective (hy1.trans h.symm))
          have hstep : ψ^[n - 2] (ψ x) = ψ^[n] y.val := by
            have h1 : ψ^[n - 2] (ψ (ψ y.val)) = ψ^[n] y.val := by
              rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
              congr 1; omega
            rwa [hy1] at h1
          obtain ⟨m, hm⟩ := ih (n - 2) (by omega) ⟨ψ x, hψx_ne⟩ (hstep.symm ▸ hne)
          refine ⟨m + 1, ?_⟩
          rw [Function.iterate_succ_apply, splicePerm_apply_of_ne ψ y.property, ite_eq_left hy1,
            hm, hstep]
        · have hstep : ψ^[n - 1] (ψ y.val) = ψ^[n] y.val := by
            rw [← Function.iterate_succ_apply]; congr 1; omega
          obtain ⟨m, hm⟩ := ih (n - 1) (by omega) ⟨ψ y.val, hy1⟩ (hstep.symm ▸ hne)
          refine ⟨m + 1, ?_⟩
          rw [Function.iterate_succ_apply, splicePerm_apply_of_ne ψ y.property, ite_eq_right hy1,
            hm, hstep]

private lemma permOrbitCount_spliceRestrict {α : Type u} [Fintype α] [DecidableEq α]
    (ψ : Equiv.Perm α) (x : α) :
    permOrbitCount (spliceRestrict ψ x) + (if ψ x = x then 1 else 0) = permOrbitCount ψ := by
  let S := (Finset.univ : Finset α).image (permOrbitFinset ψ)
  let S' := (Finset.univ : Finset {y : α // y ≠ x}).image (permOrbitFinset (spliceRestrict ψ x))
  let T := S'.image (Finset.image Subtype.val)
  have hT_card : T.card = S'.card :=
    Finset.card_image_of_injective S' (Finset.image_injective Subtype.val_injective)
  change S'.card + (if ψ x = x then 1 else 0) = S.card
  rw [← hT_card]
  by_cases hfix : ψ x = x
  · rw [ite_eq_left hfix]
    have hOx : permOrbitFinset ψ x = {x} := by
      ext z
      rw [mem_permOrbitFinset_iff, Finset.mem_singleton]
      have hfixk : ∀ k : ℕ, ψ^[k] x = x := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
      simp [hfixk, eq_comm]
    have hT_eq : T = S.erase {x} := by
      ext O
      simp only [T, S', S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨O', ⟨z, rfl⟩, rfl⟩
        rw [permOrbitFinset_spliceRestrict]
        have hx_not : x ∉ permOrbitFinset ψ z.val := fun h => by
          have hz_in : z.val ∈ permOrbitFinset ψ x := permOrbitFinset_symm h
          rw [hOx, Finset.mem_singleton] at hz_in
          exact z.property hz_in
        rw [Finset.erase_eq_of_notMem hx_not]
        exact ⟨fun heq => hx_not (heq ▸ Finset.mem_singleton_self x), z.val, rfl⟩
      · rintro ⟨hne, z, rfl⟩
        have hzx : z ≠ x := fun h => hne (h ▸ hOx)
        have hx_not : x ∉ permOrbitFinset ψ z := fun h =>
          hzx (Finset.mem_singleton.mp (hOx ▸ permOrbitFinset_symm h))
        refine ⟨permOrbitFinset (spliceRestrict ψ x) ⟨z, hzx⟩, ⟨⟨z, hzx⟩, rfl⟩, ?_⟩
        rw [permOrbitFinset_spliceRestrict, Finset.erase_eq_of_notMem hx_not]
    have hmem : ({x} : Finset α) ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hOx⟩
    rw [hT_eq, Finset.card_erase_add_one hmem]
  · rw [ite_eq_right hfix, add_zero]
    have hT_eq : T = S.image (fun O => O.erase x) := by
      ext O
      simp only [T, S', S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨O', ⟨z, rfl⟩, rfl⟩
        exact ⟨permOrbitFinset ψ z.val, ⟨z.val, rfl⟩, (permOrbitFinset_spliceRestrict ψ x z).symm⟩
      · rintro ⟨O₀, ⟨z, rfl⟩, rfl⟩
        by_cases hzx : z = x
        · subst hzx
          have hmem_ψx : ψ z ∈ permOrbitFinset ψ z :=
            (mem_permOrbitFinset_iff ψ z (ψ z)).mpr ⟨1, rfl⟩
          refine ⟨permOrbitFinset (spliceRestrict ψ z) ⟨ψ z, hfix⟩, ⟨⟨ψ z, hfix⟩, rfl⟩, ?_⟩
          rw [permOrbitFinset_spliceRestrict, permOrbitFinset_eq_of_mem hmem_ψx]
        · refine ⟨permOrbitFinset (spliceRestrict ψ x) ⟨z, hzx⟩, ⟨⟨z, hzx⟩, rfl⟩, ?_⟩
          exact permOrbitFinset_spliceRestrict ψ x ⟨z, hzx⟩
    rw [hT_eq]
    refine Finset.card_image_of_injOn fun O₁ hO₁ O₂ hO₂ heq => ?_
    rcases Finset.mem_image.mp hO₁ with ⟨z₁, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨z₂, -, rfl⟩
    have hne_empty : ((permOrbitFinset ψ z₁).erase x).Nonempty := by
      by_cases hz₁ : z₁ = x
      · subst hz₁
        exact ⟨ψ z₁, Finset.mem_erase.mpr
          ⟨hfix, (mem_permOrbitFinset_iff ψ z₁ (ψ z₁)).mpr ⟨1, rfl⟩⟩⟩
      · exact ⟨z₁, Finset.mem_erase.mpr ⟨hz₁, mem_permOrbitFinset_self ψ z₁⟩⟩
    obtain ⟨w, hw⟩ := hne_empty
    have hw1 : w ∈ permOrbitFinset ψ z₁ := (Finset.mem_erase.mp hw).right
    have hw2 : w ∈ permOrbitFinset ψ z₂ := (Finset.mem_erase.mp (heq ▸ hw)).right
    exact (permOrbitFinset_eq_of_mem hw1).symm.trans (permOrbitFinset_eq_of_mem hw2)

end PermOrbits

/-! #### Connected components, degrees, edges, and `rotationSystem_basic_and_bridge_laws` -/

section BasicGraphLaws

private lemma reachBall_mono {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    reachBall G u k₁ ⊆ reachBall G u k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro x hx
    exact Finset.mem_union_left _ (ih hx)

private lemma mem_reachBall_of_walk {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) :
    v ∈ reachBall G u p.length := by
  induction p with
  | nil => exact Finset.mem_singleton_self _
  | @cons a b c hab p ih =>
    have hstep : ∀ {k : ℕ} {x y : V}, y ∈ reachBall G x k →
        ∀ {z : V}, G.Adj z x → y ∈ reachBall G z (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro x y hy z hzx
        rw [reachBall, Finset.mem_singleton] at hy
        subst hy
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, z, Finset.mem_singleton_self z, hzx⟩)
      | succ k ihk =>
        intro x y hy z hzx
        rcases Finset.mem_union.mp hy with hy_old | hy_new
        · exact Finset.mem_union_left _ (ihk hy_old hzx)
        · rcases Finset.mem_filter.mp hy_new with ⟨-, w, hw, hwy⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, w, ihk hw hzx, hwy⟩)
    exact hstep ih hab

private lemma reachable_of_mem_reachBall {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {k : ℕ}
    (hv : v ∈ reachBall G u k) : G.Reachable u v := by
  induction k generalizing v with
  | zero =>
    rw [reachBall, Finset.mem_singleton] at hv
    subst hv
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    rcases Finset.mem_union.mp hv with hv_old | hv_new
    · exact ih hv_old
    · rcases Finset.mem_filter.mp hv_new with ⟨-, w, hw, hwv⟩
      exact (ih hw).trans hwv.reachable

private lemma mem_compFinset_iff_reachable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    v ∈ compFinset G u ↔ G.Reachable u v := by
  constructor
  · exact reachable_of_mem_reachBall
  · intro h
    obtain ⟨p⟩ := h
    let q := p.toPath
    have hlen : q.val.length ≤ Fintype.card V := by
      have hnd := q.property.support_nodup
      have hcard : q.val.support.length ≤ Fintype.card V := hnd.length_le_card
      have hsup := q.val.length_support
      omega
    exact reachBall_mono G u hlen (mem_reachBall_of_walk q.val)

private lemma compFinset_eq_of_reachable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    compFinset G u = compFinset G v := by
  ext w
  rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
  exact ⟨fun huw => h.symm.trans huw, fun hvw => h.trans hvw⟩

private lemma graphCompCount_eq_one_iff_connected {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCompCount G = 1 ↔ G.Connected := by
  unfold graphCompCount
  constructor
  · intro h1
    rw [Finset.card_eq_one] at h1
    obtain ⟨C, hC⟩ := h1
    have hne : (Finset.univ : Finset V).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.image_empty] at hC
      exact (Finset.singleton_nonempty C).ne_empty hC.symm
    obtain ⟨v₀, -⟩ := hne
    have : Nonempty V := ⟨v₀⟩
    refine ⟨fun u v => ?_⟩
    have hu : compFinset G u = C := by
      have hm : compFinset G u ∈ ({C} : Finset (Finset V)) :=
        hC ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      exact Finset.mem_singleton.mp hm
    have hv : compFinset G v = C := by
      have hm : compFinset G v ∈ ({C} : Finset (Finset V)) :=
        hC ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      exact Finset.mem_singleton.mp hm
    have hv_mem : v ∈ compFinset G u := by
      rw [hu, ← hv, mem_compFinset_iff_reachable]
    exact (mem_compFinset_iff_reachable G u v).mp hv_mem
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have himg : (Finset.univ : Finset V).image (compFinset G) = {compFinset G v₀} := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        exact compFinset_eq_of_reachable (hconn u v₀)
      · rintro rfl
        exact ⟨v₀, rfl⟩
    rw [himg, Finset.card_singleton]

private lemma degree_eq_card_filter_adj {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter fun w : V => G.Adj v w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma isoCount_eq_zero_of_forall_adj {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ u : V, ∃ w : V, G.Adj u w) :
    isoCount G = 0 := by
  unfold isoCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _; push Not; exact h u

private lemma isoCount_eq_zero_of_pos_degree {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    isoCount G = 0 :=
  isoCount_eq_zero_of_forall_adj G fun v => by
    have hpos : 0 < (Finset.univ.filter fun w : V => G.Adj v w).card := by
      rw [← degree_eq_card_filter_adj]; exact hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).right⟩

private lemma deleteEdge_adj_iff {V : Type u} {G : SimpleGraph V} {u v x y : V} :
    (G.deleteEdges {s(u, v)}).Adj x y ↔
      G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

/-- Fundamental properties of `compFinset`, `graphCompCount`, dart cardinality, and face-length
sum `∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card`. -/
theorem rotationSystem_basic_and_bridge_laws {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ u v : V, v ∈ compFinset G u ↔ G.Reachable u v) ∧
    (graphCompCount G = 1 ↔ G.Connected) ∧
    Fintype.card G.Dart = 2 * G.edgeFinset.card ∧
    (∀ R : GraphRotationSystem G,
      ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card ∧
      (isoCount G = 0 → faceCount R = permOrbitCount (faceNext R))) := by
  have hcard_eq : Fintype.card G.Dart = 2 * G.edgeFinset.card :=
    G.dart_card_eq_sum_degrees.trans G.sum_degrees_eq_twice_card_edges
  refine ⟨mem_compFinset_iff_reachable G, graphCompCount_eq_one_iff_connected G,
    hcard_eq, fun R => ⟨?_, fun hiso => by unfold faceCount; omega⟩⟩
  rw [dartFaceSet, sum_card_permOrbitFinset_eq_card, hcard_eq]

end BasicGraphLaws

/-! #### Edge deletion on rotation systems and the Euler–Poincaré identity -/

section DeleteEdgeAndEuler

private def dartDelEquiv {V : Type u} {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Dart ≃
      {d : G.Dart //
        d ≠ ⟨(u, v), huv⟩ ∧ d ≠ ⟨(v, u), huv.symm⟩} where
  toFun d :=
    have hd := deleteEdge_adj_iff.mp d.adj
    ⟨⟨d.toProd, hd.left⟩,
      ⟨fun h => hd.right (Or.inl ⟨congrArg (fun x : G.Dart => x.fst) h,
          congrArg (fun x : G.Dart => x.snd) h⟩),
       fun h => hd.right (Or.inr ⟨congrArg (fun x : G.Dart => x.fst) h,
          congrArg (fun x : G.Dart => x.snd) h⟩)⟩⟩
  invFun d := ⟨d.val.toProd, deleteEdge_adj_iff.mpr ⟨d.val.adj, fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact d.property.left (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · exact d.property.right (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))⟩⟩
  left_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl))

private def dartTwoComplEquiv {α : Type u} {x y : α} (hxy : x ≠ y) :
    {z : α // z ≠ x ∧ z ≠ y} ≃
      {w : {z : α // z ≠ x} // w ≠ ⟨y, hxy.symm⟩} where
  toFun z := ⟨⟨z.val, z.property.left⟩, fun h => z.property.right (congrArg Subtype.val h)⟩
  invFun w := ⟨w.val.val, ⟨w.val.property, fun h => w.property (Subtype.ext h)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Induced rotation system `deleteEdgeRot R huv` on `G.deleteEdges {s(u, v)}` obtained by
splicing out
the two opposite darts `(u, v)` and `(v, u)` from the vertex rotations at `u` and `v`. -/
def deleteEdgeRot {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v) : GraphRotationSystem (G.deleteEdges {s(u, v)}) :=
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hne_d : duv ≠ dvu := fun h =>
    G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)
  let ρ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict R.rot duv
  let ρ₂ : Equiv.Perm {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    spliceRestrict ρ₁ ⟨dvu, hne_d.symm⟩
  let e : (G.deleteEdges {s(u, v)}).Dart ≃
      {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    (dartDelEquiv huv).trans (dartTwoComplEquiv hne_d)
  { rot := e.symm.permCongr ρ₂
    rot_fst := fun d => by
      have hstep : ∀ z : G.Dart, (splicePerm R.rot duv z).fst = z.fst := fun z => by
        by_cases hz : z = duv
        · subst hz; rw [splicePerm_self]
        · rw [splicePerm_apply_of_ne R.rot hz]
          split_ifs with hhit
          · rw [R.rot_fst, ← hhit, R.rot_fst]
          · exact R.rot_fst z
      have hstep2 : ∀ w : {z : G.Dart // z ≠ duv},
          (splicePerm ρ₁ ⟨dvu, hne_d.symm⟩ w).val.fst = w.val.fst := fun w => by
        by_cases hw : w = ⟨dvu, hne_d.symm⟩
        · subst hw; rw [splicePerm_self]
        · rw [splicePerm_apply_of_ne ρ₁ hw]
          split_ifs with hhit
          · calc (ρ₁ ⟨dvu, hne_d.symm⟩).val.fst = dvu.fst := hstep dvu
              _ = (ρ₁ w).val.fst := (congrArg (fun t : {z : G.Dart // z ≠ duv} =>
                  t.val.fst) hhit).symm
              _ = w.val.fst := hstep w.val
          · exact hstep w.val
      exact hstep2 (e d)
    rot_single_orbit := fun d₁ d₂ hfst => by
      have h1 : d₂ ∈ permOrbitFinset (e.symm.permCongr ρ₂) d₁ ↔
          e d₂ ∈ permOrbitFinset ρ₂ (e d₁) := by
        have hpc := permOrbitFinset_permCongr e.symm ρ₂ (e d₁)
        rw [Equiv.symm_apply_apply] at hpc
        rw [hpc, Finset.mem_image]
        constructor
        · rintro ⟨w, hw, hwd⟩
          have : e d₂ = w := by rw [← hwd, Equiv.apply_symm_apply]
          rwa [this]
        · intro h
          exact ⟨e d₂, h, Equiv.symm_apply_apply e d₂⟩
      rw [h1]
      have h2 : (permOrbitFinset ρ₂ (e d₁)).image Subtype.val =
          (permOrbitFinset ρ₁ (e d₁).val).erase ⟨dvu, hne_d.symm⟩ :=
        permOrbitFinset_spliceRestrict ρ₁ ⟨dvu, hne_d.symm⟩ (e d₁)
      have h3 : (permOrbitFinset ρ₁ (e d₁).val).image Subtype.val =
          (permOrbitFinset R.rot (e d₁).val.val).erase duv :=
        permOrbitFinset_spliceRestrict R.rot duv (e d₁).val
      have horb_R : (e d₂).val.val ∈ permOrbitFinset R.rot (e d₁).val.val :=
        R.rot_single_orbit (e d₁).val.val (e d₂).val.val hfst
      have hmem3 : (e d₂).val.val ∈ (permOrbitFinset ρ₁ (e d₁).val).image Subtype.val := by
        rw [h3]
        exact Finset.mem_erase.mpr ⟨(e d₂).val.property, horb_R⟩
      have hmem_ρ₁ : (e d₂).val ∈ permOrbitFinset ρ₁ (e d₁).val := by
        rcases Finset.mem_image.mp hmem3 with ⟨w, hw, hweq⟩
        exact (Subtype.ext hweq) ▸ hw
      have hmem2 : (e d₂).val ∈ (permOrbitFinset ρ₂ (e d₁)).image Subtype.val := by
        rw [h2]
        exact Finset.mem_erase.mpr ⟨(e d₂).property, hmem_ρ₁⟩
      rcases Finset.mem_image.mp hmem2 with ⟨w, hw, hweq⟩
      exact (Subtype.ext hweq) ▸ hw }

private lemma faceNext_deleteEdgeRot_eq {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v) :
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    let hne_d : duv ≠ dvu := fun h =>
      G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)
    let e : (G.deleteEdges {s(u, v)}).Dart ≃
        {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
      (dartDelEquiv huv).trans (dartTwoComplEquiv hne_d)
    faceNext (deleteEdgeRot R huv) =
      e.symm.permCongr (spliceTwoRestrict (faceNext R * Equiv.swap duv dvu) hne_d) := by
  intro duv dvu hne_d e
  let φmid : Equiv.Perm (G.Dart) := faceNext R * Equiv.swap duv dvu
  let φ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict φmid duv
  let φ₂ : Equiv.Perm {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    spliceTwoRestrict φmid hne_d
  have hrev_duv : SimpleGraph.Dart.symm duv = dvu := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  have hrev_dvu : SimpleGraph.Dart.symm dvu = duv := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  have hφmid_duv : φmid duv = R.rot duv := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
    rw [Equiv.swap_apply_left, hrev_dvu]
  have hφmid_dvu : φmid dvu = R.rot dvu := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu dvu)) = R.rot dvu
    rw [Equiv.swap_apply_right, hrev_duv]
  have hrot_duv_ne_dvu : R.rot duv ≠ dvu := fun h =>
    G.ne_of_adj huv ((R.rot_fst duv).symm.trans (congrArg (fun x : G.Dart => x.fst) h))
  have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst dvu).symm.trans (congrArg (fun x : G.Dart => x.fst) h)).symm
  refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
  change ((deleteEdgeRot R huv).rot d.symm).toProd =
    (e.symm (φ₂ (e d))).toProd
  have he_rev : (e (SimpleGraph.Dart.symm d)).val.val = SimpleGraph.Dart.symm (e d).val.val := rfl
  let x : G.Dart := (e d).val.val
  have hx_ne_duv : x ≠ duv := (e d).val.property
  have hx_ne_dvu : x ≠ dvu := fun h => (e d).property (Subtype.ext h)
  let rx : G.Dart := SimpleGraph.Dart.symm x
  have hrx_ne_duv : rx ≠ duv := fun h => hx_ne_dvu (by
    have h1 := congrArg SimpleGraph.Dart.symm h
    have h2 : SimpleGraph.Dart.symm rx = x := SimpleGraph.Dart.symm_symm x
    exact h2.symm.trans (h1.trans hrev_duv))
  have hrx_ne_dvu : rx ≠ dvu := fun h => hx_ne_duv (by
    have h1 := congrArg SimpleGraph.Dart.symm h
    have h2 : SimpleGraph.Dart.symm rx = x := SimpleGraph.Dart.symm_symm x
    exact h2.symm.trans (h1.trans hrev_dvu))
  have hφmid_x : φmid x = R.rot rx := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu x)) = R.rot (SimpleGraph.Dart.symm x)
    rw [Equiv.swap_apply_of_ne_of_ne hx_ne_duv hx_ne_dvu]
  have hφ₁_dvu : (φ₁ ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm φmid duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne φmid hne_d.symm, hφmid_dvu, ite_eq_right hrot_dvu_ne_duv]
  have hρ₁_dvu : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm R.rot duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu_ne_duv]
  have hφ₁_x : (φ₁ ⟨x, hx_ne_duv⟩).val =
      (spliceRestrict R.rot duv ⟨rx, hrx_ne_duv⟩).val := by
    change splicePerm φmid duv x = splicePerm R.rot duv rx
    rw [splicePerm_apply_of_ne φmid hx_ne_duv, splicePerm_apply_of_ne R.rot hrx_ne_duv,
      hφmid_x, hφmid_duv]
  have h_lhs : ((deleteEdgeRot R huv).rot d.symm).toProd =
      (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩
        ⟨rx, hrx_ne_duv⟩).val.toProd := by
    change (e.symm (spliceRestrict (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩
      (e d.symm))).toProd = _
    rfl
  have h_rhs : (e.symm (φ₂ (e d))).toProd =
      (splicePerm φ₁ ⟨dvu, hne_d.symm⟩ ⟨x, hx_ne_duv⟩).val.toProd := rfl
  rw [h_lhs, h_rhs]
  congr 1
  congr 1
  have hne1 : (⟨rx, hrx_ne_duv⟩ : {z : G.Dart // z ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
    fun h => hrx_ne_dvu (congrArg Subtype.val h)
  have hne2 : (⟨x, hx_ne_duv⟩ : {z : G.Dart // z ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
    fun h => hx_ne_dvu (congrArg Subtype.val h)
  rw [splicePerm_apply_of_ne (spliceRestrict R.rot duv) hne1,
    splicePerm_apply_of_ne φ₁ hne2]
  have heq_sub : φ₁ ⟨x, hx_ne_duv⟩ = spliceRestrict R.rot duv ⟨rx, hrx_ne_duv⟩ :=
    Subtype.ext hφ₁_x
  rw [heq_sub]
  split_ifs
  · exact Subtype.ext (hρ₁_dvu.trans hφ₁_dvu.symm)
  · rfl

private lemma graphEdgeCount_delEdgeGraph {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hne : duv ≠ dvu := fun h =>
    G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)
  have hcard : Fintype.card ((G.deleteEdges {s(u, v)}).Dart) + 2 = Fintype.card (G.Dart) := by
    rw [Fintype.card_congr (dartDelEquiv huv),
      Fintype.card_congr (dartTwoComplEquiv hne),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hge2 : 2 ≤ Fintype.card (G.Dart) := by
      have hsub : ({duv, dvu} : Finset (G.Dart)) ⊆ Finset.univ := Finset.subset_univ _
      have hc2 : ({duv, dvu} : Finset (G.Dart)).card = 2 := Finset.card_pair hne
      simpa [hc2] using Finset.card_le_card hsub
    omega
  have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
  have h2 := (rotationSystem_basic_and_bridge_laws (G.deleteEdges {s(u, v)})).right.right.left
  omega

private lemma isoCount_delEdgeGraph {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v) :
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    isoCount (G.deleteEdges {s(u, v)}) =
      isoCount G + (if R.rot duv = duv then 1 else 0) + (if R.rot dvu = dvu then 1 else 0) := by
  intro duv dvu
  have hrot_fix_iff : ∀ {a b : V} (hab : G.Adj a b),
      R.rot ⟨(a, b), hab⟩ = ⟨(a, b), hab⟩ ↔ ∀ w : V, ¬ (G.deleteEdges {s(a, b)}).Adj a w := by
    intro a b hab
    let dab : G.Dart := ⟨(a, b), hab⟩
    constructor
    · intro hfix w hwadj
      have horb : (⟨(a, w), hwadj.left⟩ : G.Dart) ∈ permOrbitFinset R.rot dab :=
        R.rot_single_orbit dab ⟨(a, w), hwadj.left⟩ rfl
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot dab _).mp horb
      have hfixk : ∀ n : ℕ, R.rot^[n] dab = dab := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hfixk k] at hk
      have hwb : w = b := (congrArg (fun d : G.Dart => d.snd) hk).symm
      exact (deleteEdge_adj_iff.mp hwadj).right (Or.inl ⟨rfl, hwb⟩)
    · intro hiso
      by_contra hne
      have hfst : (R.rot dab).fst = a := R.rot_fst dab
      let w := (R.rot dab).snd
      have haw : G.Adj a w := hfst ▸ (R.rot dab).adj
      have hwb : w ≠ b := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
      exact hiso w (deleteEdge_adj_iff.mpr ⟨haw, fun h => by
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hwb h2
        · exact G.ne_of_adj hab h1⟩)
  have hdel_comm : G.deleteEdges {s(v, u)} = G.deleteEdges {s(u, v)} := by
    rw [Sym2.eq_swap]
  have hu_iff : R.rot duv = duv ↔ ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj u w := hrot_fix_iff huv
  have hv_iff : R.rot dvu = dvu ↔ ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj v w := by
    rw [← hdel_comm]; exact hrot_fix_iff huv.symm
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let I := Finset.univ.filter fun x : V => ∀ w : V, ¬ G.Adj x w
  let I' := Finset.univ.filter fun x : V => ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj x w
  have hI_sub : I ⊆ I' := by
    intro x hx
    simp only [I, I', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun w hw => hx w hw.left
  have hI'_diff : I' \ I =
      (if R.rot duv = duv then {u} else ∅) ∪ (if R.rot dvu = dvu then {v} else ∅) := by
    ext x
    simp only [Finset.mem_sdiff, I', I, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨hx', hnx⟩
      push Not at hnx
      obtain ⟨w, hxw⟩ := hnx
      have hhit : (x = u ∧ w = v) ∨ (x = v ∧ w = u) := by
        by_contra hno
        exact hx' w (deleteEdge_adj_iff.mpr ⟨hxw, hno⟩)
      rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [ite_eq_left (hu_iff.mpr hx')]; exact Finset.mem_singleton_self _
      · right; rw [ite_eq_left (hv_iff.mpr hx')]; exact Finset.mem_singleton_self _
    · rintro (hu_m | hv_m)
      · split_ifs at hu_m with hru
        · rw [Finset.mem_singleton.mp hu_m]
          exact ⟨hu_iff.mp hru, fun h => h v huv⟩
        · exact absurd hu_m (Finset.notMem_empty _)
      · split_ifs at hv_m with hrv
        · rw [Finset.mem_singleton.mp hv_m]
          exact ⟨hv_iff.mp hrv, fun h => h u huv.symm⟩
        · exact absurd hv_m (Finset.notMem_empty _)
  have hcard_sdiff : (I' \ I).card =
      (if R.rot duv = duv then 1 else 0) + (if R.rot dvu = dvu then 1 else 0) := by
    rw [hI'_diff, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [huv_ne]
  have hsum := Finset.card_sdiff_add_card_eq_card hI_sub
  change I'.card = I.card + _ + _
  omega

private lemma faceCount_deleteEdgeRot_cases {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v) :
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    (dvu ∉ permOrbitFinset (faceNext R) duv →
      faceCount (deleteEdgeRot R huv) + 1 = faceCount R) ∧
    (dvu ∈ permOrbitFinset (faceNext R) duv →
      faceCount (deleteEdgeRot R huv) = faceCount R + 1) := by
  intro duv dvu
  have hne_d : duv ≠ dvu := fun h =>
    G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)
  let φmid : Equiv.Perm (G.Dart) := faceNext R * Equiv.swap duv dvu
  let φ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict φmid duv
  have hcnt_eq : permOrbitCount (faceNext (deleteEdgeRot R huv)) =
      permOrbitCount (spliceTwoRestrict φmid hne_d) := by
    rw [faceNext_deleteEdgeRot_eq R huv, permOrbitCount_permCongr]
  have hφmid_duv : φmid duv = R.rot duv := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
    rw [Equiv.swap_apply_left]; rfl
  have hφmid_dvu : φmid dvu = R.rot dvu := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu dvu)) = R.rot dvu
    rw [Equiv.swap_apply_right]; rfl
  have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst dvu).symm.trans (congrArg (fun x : G.Dart => x.fst) h)).symm
  have hφ₁_dvu : (φ₁ ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm φmid duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne φmid hne_d.symm, hφmid_dvu, ite_eq_right hrot_dvu_ne_duv]
  have hfix1 : (φmid duv = duv) ↔ (R.rot duv = duv) := by rw [hφmid_duv]
  have hfix2 : (φ₁ ⟨dvu, hne_d.symm⟩ = ⟨dvu, hne_d.symm⟩) ↔ (R.rot dvu = dvu) := by
    constructor
    · intro h; rw [← hφ₁_dvu, h]
    · intro h; exact Subtype.ext (hφ₁_dvu.trans h)
  have hs1 := permOrbitCount_spliceRestrict φmid duv
  have hs2 := permOrbitCount_spliceRestrict φ₁ ⟨dvu, hne_d.symm⟩
  simp only [hfix1] at hs1
  simp only [hfix2] at hs2
  change permOrbitCount φ₁ + (if R.rot duv = duv then 1 else 0) = permOrbitCount φmid at hs1
  change permOrbitCount (spliceTwoRestrict φmid hne_d) + (if R.rot dvu = dvu then 1 else 0) =
    permOrbitCount φ₁ at hs2
  have hiso := isoCount_delEdgeGraph R huv
  dsimp only [duv, dvu] at hs1 hs2
  have hbridge : faceCount (deleteEdgeRot R huv) = permOrbitCount φmid + isoCount G := by
    unfold faceCount
    rw [hcnt_eq, hiso]
    omega
  constructor
  · intro hnot
    have hsw : permOrbitCount φmid + 1 = permOrbitCount (faceNext R) :=
      permOrbitCount_mul_swap_of_notMem (faceNext R) hnot
    rw [hbridge]
    unfold faceCount
    omega
  · intro hmem
    have hsw : permOrbitCount φmid = permOrbitCount (faceNext R) + 1 :=
      permOrbitCount_mul_swap_of_mem (faceNext R) hne_d hmem
    rw [hbridge]
    unfold faceCount
    omega

private lemma reachable_delEdge_of_diff_face {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v)
    (hnot : (⟨(v, u), huv.symm⟩ : G.Dart) ∉ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hex_p : ∃ p : ℕ, 0 < p ∧ (faceNext R)^[p] duv = duv :=
    (faceNext R).injective.mem_periodicPts duv
  let p := Nat.find hex_p
  have hp : 0 < p ∧ (faceNext R)^[p] duv = duv := Nat.find_spec hex_p
  have hstep_fst : ∀ d : G.Dart, (faceNext R d).fst = d.snd := fun d => by
    change (R.rot (SimpleGraph.Dart.symm d)).fst = d.snd
    rw [R.rot_fst]; rfl
  have hwalk : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      (G.deleteEdges {s(u, v)}).Reachable v ((faceNext R)^[k] duv).fst := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · change (G.deleteEdges {s(u, v)}).Reachable v (faceNext R duv).fst
        rw [hstep_fst]
      · have hprev := ih hm_pos (by omega)
        let dm := (faceNext R)^[m] duv
        have hdm_ne_duv : dm ≠ duv := fun h => Nat.find_min hex_p (by omega) ⟨hm_pos, h⟩
        have hdm_ne_dvu : dm ≠ dvu := fun h =>
          hnot ((mem_permOrbitFinset_iff (faceNext R) duv dvu).mpr ⟨m, h⟩)
        have hadj_del : (G.deleteEdges {s(u, v)}).Adj dm.fst dm.snd := by
          refine deleteEdge_adj_iff.mpr ⟨dm.adj, fun h => ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hdm_ne_duv (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
          · exact hdm_ne_dvu (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
        have hnext_fst : ((faceNext R)^[m + 1] duv).fst = dm.snd := by
          rw [Function.iterate_succ_apply']; exact hstep_fst dm
        rw [hnext_fst]
        exact hprev.trans hadj_del.reachable
  have hvu := hwalk p hp.left le_rfl
  rw [hp.right] at hvu
  exact hvu.symm

private lemma graphCompCount_delEdge_of_reachable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hreach : (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G := by
  have hle : (G.deleteEdges {s(u, v)}) ≤ G := fun _ _ h => h.left
  have hreach_iff : ∀ x y : V, (G.deleteEdges {s(u, v)}).Reachable x y ↔ G.Reachable x y := by
    intro x y
    refine ⟨fun h => h.mono hle, fun h => ?_⟩
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hab' : (G.deleteEdges {s(u, v)}).Reachable a b := by
        by_cases hhit : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · exact hreach.symm
        · exact SimpleGraph.Adj.reachable (deleteEdge_adj_iff.mpr ⟨hab, hhit⟩)
      exact hab'.trans ih
  have hcomp_eq : compFinset (G.deleteEdges {s(u, v)}) = compFinset G := by
    funext x; ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable, hreach_iff]
  unfold graphCompCount
  rw [hcomp_eq]

private lemma graphCompCount_delEdge_of_not_reachable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 := by
  let G' := (G.deleteEdges {s(u, v)})
  have hle : G' ≤ G := fun _ _ h => h.left
  have hsplit : ∀ w : V, G.Reachable u w → G'.Reachable u w ∨ G'.Reachable v w := by
    have hgen : ∀ {x y : V} (r : G.Walk x y),
        (G'.Reachable u x ∨ G'.Reachable v x) → G'.Reachable u y ∨ G'.Reachable v y := by
      intro x y r
      induction r with
      | nil => exact id
      | @cons x₁ x₂ x₃ hx₁₂ _ ihr =>
        intro hx₁
        apply ihr
        by_cases hhit : (x₁ = u ∧ x₂ = v) ∨ (x₁ = v ∧ x₂ = u)
        · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hadj : G'.Adj x₁ x₂ := deleteEdge_adj_iff.mpr ⟨hx₁₂, hhit⟩
          exact hx₁.elim (fun h => Or.inl (h.trans hadj.reachable))
            (fun h => Or.inr (h.trans hadj.reachable))
    intro w hw
    obtain ⟨p⟩ := hw
    exact hgen p (Or.inl (SimpleGraph.Reachable.refl u))
  have hother : ∀ x : V, ¬ G.Reachable u x → compFinset G' x = compFinset G x := by
    have hwalk : ∀ {a c : V} (p : G.Walk a c), ¬ G.Reachable u a → G'.Reachable a c := by
      intro a c p
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        intro hna
        have hnb : ¬ G.Reachable u b := fun h => hna (h.trans hab.symm.reachable)
        have hne_uv : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
          rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
          · exact hna (SimpleGraph.Reachable.refl _)
          · exact hna huv.reachable
        have hadj' : G'.Adj a b := deleteEdge_adj_iff.mpr ⟨hab, hne_uv⟩
        exact hadj'.reachable.trans (ih hnb)
    intro x hnx
    ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
    refine ⟨fun h => h.mono hle, fun h => ?_⟩
    obtain ⟨p⟩ := h
    exact hwalk p hnx
  let S := (Finset.univ : Finset V).image (compFinset G)
  let S' := (Finset.univ : Finset V).image (compFinset G')
  let Cu := compFinset G u
  let Cu' := compFinset G' u
  let Cv' := compFinset G' v
  have hCu_mem : Cu ∈ S := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hCu'_ne_Cv' : Cu' ≠ Cv' := fun h => by
    have hv_in : v ∈ Cu' :=
      h ▸ (mem_compFinset_iff_reachable G' v v).mpr (SimpleGraph.Reachable.refl v)
    exact hnot ((mem_compFinset_iff_reachable G' u v).mp hv_in)
  have hCu'_not_rest : Cu' ∉ S.erase Cu := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hmemS⟩
    rcases Finset.mem_image.mp hmemS with ⟨x, -, hx⟩
    have hu_in : u ∈ compFinset G x :=
      hx ▸ (mem_compFinset_iff_reachable G' u u).mpr (SimpleGraph.Reachable.refl u)
    exact hne (hx.symm.trans (compFinset_eq_of_reachable
      ((mem_compFinset_iff_reachable G x u).mp hu_in)))
  have hCv'_not_rest : Cv' ∉ S.erase Cu := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hmemS⟩
    rcases Finset.mem_image.mp hmemS with ⟨x, -, hx⟩
    have hv_in : v ∈ compFinset G x :=
      hx ▸ (mem_compFinset_iff_reachable G' v v).mpr (SimpleGraph.Reachable.refl v)
    exact hne (hx.symm.trans (compFinset_eq_of_reachable
      (((mem_compFinset_iff_reachable G x v).mp hv_in).trans huv.symm.reachable)))
  have hS'_eq : S' = insert Cu' (insert Cv' (S.erase Cu)) := by
    ext C
    simp only [S', S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hux : G.Reachable u x
      · rcases hsplit x hux with h1 | h2
        · left; exact (compFinset_eq_of_reachable h1).symm
        · right; left; exact (compFinset_eq_of_reachable h2).symm
      · right; right
        rw [hother x hux]
        refine ⟨fun heq => hux ?_, x, rfl⟩
        have hx_in : x ∈ Cu :=
          heq ▸ (mem_compFinset_iff_reachable G x x).mpr (SimpleGraph.Reachable.refl x)
        exact (mem_compFinset_iff_reachable G u x).mp hx_in
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      · have hnx : ¬ G.Reachable u x := fun h => hne (compFinset_eq_of_reachable h.symm)
        exact ⟨x, hother x hnx⟩
  change S'.card = S.card + 1
  rw [hS'_eq, Finset.card_insert_of_notMem (by simp [hCu'_ne_Cv', hCu'_not_rest]),
    Finset.card_insert_of_notMem hCv'_not_rest, Finset.card_erase_of_mem hCu_mem]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨Cu, hCu_mem⟩
  omega

private lemma euler_induction {V : Type u} [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G),
      G.edgeFinset.card = k →
      Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
      Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) := by
  intro k
  induction k with
  | zero =>
    intro G _ R hk0
    have hdart0 : Fintype.card (G.Dart) = 0 := by
      have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
      omega
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv => by
      have hpos : 0 < Fintype.card (G.Dart) := Fintype.card_pos_iff.mpr ⟨⟨(u, v), huv⟩⟩
      omega
    have horb0 : permOrbitCount (faceNext R) = 0 := by
      have hsub : IsEmpty (G.Dart) := Fintype.card_eq_zero_iff.mp hdart0
      simp [permOrbitCount]
    have hiso : isoCount G = Fintype.card V := by
      unfold isoCount
      rw [Finset.filter_true_of_mem fun v _ => fun w => hno_adj v w, Finset.card_univ]
    have hcomp : graphCompCount G = Fintype.card V := by
      unfold graphCompCount
      have hsing : compFinset G = fun u : V => ({u} : Finset V) := by
        funext u; ext v
        rw [mem_compFinset_iff_reachable, Finset.mem_singleton]
        constructor
        · rintro ⟨p⟩
          cases p with
          | nil => rfl
          | cons hab _ => exact absurd hab (hno_adj _ _)
        · rintro rfl; exact SimpleGraph.Reachable.refl _
      rw [hsing, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    have hF : faceCount R = Fintype.card V := by unfold faceCount; omega
    rw [hk0, hF, hcomp]
    exact ⟨by omega, ⟨0, by omega⟩⟩
  | succ k ih =>
    intro G _ R hk
    have hdart_pos : 0 < Fintype.card (G.Dart) := by
      have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
      omega
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hdart_pos
    let u := d.fst
    let v := d.snd
    have huv : G.Adj u v := d.adj
    let G' := (G.deleteEdges {s(u, v)})
    let R' := deleteEdgeRot R huv
    have hedge : G'.edgeFinset.card + 1 = G.edgeFinset.card := graphEdgeCount_delEdgeGraph huv
    have ⟨hle', hev'⟩ := ih G' R' (by omega)
    have hfc := faceCount_deleteEdgeRot_cases R huv
    by_cases hsame : (⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    · have hF : faceCount R' = faceCount R + 1 := hfc.right hsame
      by_cases hreach : G'.Reachable u v
      · have hC : graphCompCount G' = graphCompCount G :=
          graphCompCount_delEdge_of_reachable hreach
        obtain ⟨m, hm⟩ := hev'
        refine ⟨by omega, ⟨m + 1, ?_⟩⟩
        omega
      · have hC : graphCompCount G' = graphCompCount G + 1 :=
          graphCompCount_delEdge_of_not_reachable huv hreach
        obtain ⟨m, hm⟩ := hev'
        refine ⟨by omega, ⟨m, ?_⟩⟩
        omega
    · have hF : faceCount R' + 1 = faceCount R := hfc.left hsame
      have hreach : G'.Reachable u v := reachable_delEdge_of_diff_face R huv hsame
      have hC : graphCompCount G' = graphCompCount G :=
        graphCompCount_delEdge_of_reachable hreach
      obtain ⟨m, hm⟩ := hev'
      refine ⟨by omega, ⟨m, ?_⟩⟩
      omega

/-- Combinatorial Euler–Poincaré identity, edge-deletion trichotomy (bridge / face merge / handle
cut), genus monotonicity, and empty/edgeless/forest genus-`0` laws for ALL finite simple graphs. -/
theorem euler_poincare_and_deleteEdge_laws {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) :
    Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
    Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) ∧
    Fintype.card V + faceCount R + 2 * eulerGenus R = G.edgeFinset.card + 2 * graphCompCount G ∧
    (∀ {u v : V} (huv : G.Adj u v),
      let R' := deleteEdgeRot R huv
      (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card ∧
      eulerGenus R' ≤ eulerGenus R ∧
      ((¬ (G.deleteEdges {s(u, v)}).Reachable u v ∧
          graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 ∧
          faceCount R' = faceCount R + 1 ∧ eulerGenus R' = eulerGenus R) ∨
        ((G.deleteEdges {s(u, v)}).Reachable u v ∧
          graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G ∧
          ((faceCount R' + 1 = faceCount R ∧ eulerGenus R' = eulerGenus R) ∨
            (faceCount R' = faceCount R + 1 ∧ eulerGenus R' + 1 = eulerGenus R))))) ∧
    (G.edgeFinset.card + graphCompCount G = Fintype.card V →
      faceCount R = graphCompCount G ∧ eulerGenus R = 0) := by
  have ⟨hle, hev⟩ := euler_induction (G.edgeFinset.card) G R rfl
  have heuler : Fintype.card V + faceCount R + 2 * eulerGenus R =
      G.edgeFinset.card + 2 * graphCompCount G := by
    obtain ⟨m, hm⟩ := hev
    unfold eulerGenus
    omega
  refine ⟨hle, hev, heuler, ?_, ?_⟩
  · intro u v huv
    have hedge : (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card :=
      graphEdgeCount_delEdgeGraph huv
    have ⟨hle', hev'⟩ :=
      euler_induction ((G.deleteEdges {s(u, v)}).edgeFinset.card) (G.deleteEdges {s(u, v)})
        (deleteEdgeRot R huv) rfl
    have heuler' : Fintype.card V + faceCount (deleteEdgeRot R huv) +
        2 * eulerGenus (deleteEdgeRot R huv) =
        (G.deleteEdges {s(u, v)}).edgeFinset.card +
          2 * graphCompCount (G.deleteEdges {s(u, v)}) := by
      obtain ⟨m, hm⟩ := hev'
      unfold eulerGenus
      omega
    have hfc := faceCount_deleteEdgeRot_cases R huv
    by_cases hsame : (⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    · have hF : faceCount (deleteEdgeRot R huv) = faceCount R + 1 := hfc.right hsame
      by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
      · have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G :=
          graphCompCount_delEdge_of_reachable hreach
        refine ⟨hedge, by omega, Or.inr ⟨hreach, hC, Or.inr ⟨hF, by omega⟩⟩⟩
      · have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 :=
          graphCompCount_delEdge_of_not_reachable huv hreach
        refine ⟨hedge, by omega, Or.inl ⟨hreach, hC, hF, by omega⟩⟩
    · have hF : faceCount (deleteEdgeRot R huv) + 1 = faceCount R := hfc.left hsame
      have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
        reachable_delEdge_of_diff_face R huv hsame
      have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G :=
        graphCompCount_delEdge_of_reachable hreach
      refine ⟨hedge, by omega, Or.inr ⟨hreach, hC, Or.inl ⟨hF, by omega⟩⟩⟩
  · intro hforest
    have hge : graphCompCount G ≤ faceCount R := by
      classical
      have hC_sub : ∀ C ∈ (Finset.univ : Finset V).image (compFinset G),
          (∃ v ∈ C, ∀ w : V, ¬ G.Adj v w) ∨
          (∃ O ∈ dartFaceSet R, ∀ d ∈ O, d.fst ∈ C) := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
        by_cases hiso : ∀ w : V, ¬ G.Adj u w
        · exact Or.inl ⟨u, (mem_compFinset_iff_reachable G u u).mpr (SimpleGraph.Reachable.refl u),
            hiso⟩
        · push Not at hiso
          obtain ⟨w, huw⟩ := hiso
          let d₀ : G.Dart := ⟨(u, w), huw⟩
          refine Or.inr ⟨permOrbitFinset (faceNext R) d₀,
            Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩, fun d hd => ?_⟩
          obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) d₀ d).mp hd
          clear hd
          rw [mem_compFinset_iff_reachable]
          induction k with
          | zero => exact SimpleGraph.Reachable.refl u
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            have hfst : (faceNext R ((faceNext R)^[m] d₀)).fst =
                ((faceNext R)^[m] d₀).snd := by
              change (R.rot (SimpleGraph.Dart.symm _)).fst = _; rw [R.rot_fst]; rfl
            rw [hfst]
            exact ih.trans ((faceNext R)^[m] d₀).adj.reachable
      let isoSet := Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w
      let compSet := (Finset.univ : Finset V).image (compFinset G)
      let f_map : Finset (G.Dart) ⊕ V → Finset V := fun s =>
        match s with
        | Sum.inl O =>
          if hne : O.Nonempty then compFinset G (Classical.choose hne).fst else ∅
        | Sum.inr v => compFinset G v
      have hsurj : compSet ⊆ (Finset.disjSum (dartFaceSet R) isoSet).image f_map := by
        intro C hC
        rcases hC_sub C hC with ⟨v, hvC, hviso⟩ | ⟨O, hO, hOsub⟩
        · refine Finset.mem_image.mpr ⟨Sum.inr v,
            Finset.mem_disjSum.mpr (Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hviso⟩,
              rfl⟩), ?_⟩
          rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
          exact (compFinset_eq_of_reachable ((mem_compFinset_iff_reachable G u v).mp hvC)).symm
        · rcases Finset.mem_image.mp hO with ⟨d₀, -, rfl⟩
          have hne : (permOrbitFinset (faceNext R) d₀).Nonempty :=
            ⟨d₀, mem_permOrbitFinset_self _ _⟩
          refine Finset.mem_image.mpr ⟨Sum.inl (permOrbitFinset (faceNext R) d₀),
            Finset.mem_disjSum.mpr (Or.inl ⟨permOrbitFinset (faceNext R) d₀, hO, rfl⟩), ?_⟩
          simp only [f_map, dite_eq_left hne]
          have hd'_inC : (Classical.choose hne).fst ∈ C :=
            hOsub (Classical.choose hne) (Classical.choose_spec hne)
          rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
          exact (compFinset_eq_of_reachable ((mem_compFinset_iff_reachable G u _).mp hd'_inC)).symm
      have hle_card := (Finset.card_le_card hsurj).trans Finset.card_image_le
      rw [Finset.card_disjSum] at hle_card
      exact hle_card
    exact ⟨by omega, by omega⟩

end DeleteEdgeAndEuler

/-! ### 2. Planarity, `K_5` & `K_{3,3}`, toroidal `K_7`, & the five Platonic solids (`iff`) -/

section PlanarAndGenusBounds

/-- A finite simple graph `G` is combinatorially planar if it admits a rotation system of Euler
genus `0`. -/
@[expose] def IsCombPlanar {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ R : GraphRotationSystem G, eulerGenus R = 0

private lemma permOrbitCount_sumCongr {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    permOrbitCount (Equiv.Perm.sumCongr σ τ) = permOrbitCount σ + permOrbitCount τ := by
  have hinl : ∀ a : α, permOrbitFinset (Equiv.Perm.sumCongr σ τ) (Sum.inl a) =
      (permOrbitFinset σ a).image Sum.inl :=
    permOrbitFinset_map_of_comm σ (Equiv.Perm.sumCongr σ τ) Sum.inl (fun _ => rfl)
  have hinr : ∀ b : β, permOrbitFinset (Equiv.Perm.sumCongr σ τ) (Sum.inr b) =
      (permOrbitFinset τ b).image Sum.inr :=
    permOrbitFinset_map_of_comm τ (Equiv.Perm.sumCongr σ τ) Sum.inr (fun _ => rfl)
  unfold permOrbitCount
  let L := ((Finset.univ : Finset α).image (permOrbitFinset σ)).image
    (Finset.image (Sum.inl (β := β)))
  let R := ((Finset.univ : Finset β).image (permOrbitFinset τ)).image
    (Finset.image (Sum.inr (α := α)))
  have hunion : (Finset.univ : Finset (α ⊕ β)).image (permOrbitFinset (Equiv.Perm.sumCongr σ τ)) =
      L ∪ R := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, L, R]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with a | b
      · left; exact ⟨permOrbitFinset σ a, ⟨a, rfl⟩, (hinl a).symm⟩
      · right; exact ⟨permOrbitFinset τ b, ⟨b, rfl⟩, (hinr b).symm⟩
    · rintro (⟨O₀, ⟨a, rfl⟩, rfl⟩ | ⟨O₀, ⟨b, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, hinl a⟩
      · exact ⟨Sum.inr b, hinr b⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro O hOL hOR
    rcases Finset.mem_image.mp hOL with ⟨Oa, hOa, rfl⟩
    rcases Finset.mem_image.mp hOa with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hOR with ⟨Ob, hOb, heq⟩
    have hm : Sum.inl a ∈ Ob.image Sum.inr :=
      heq ▸ Finset.mem_image_of_mem Sum.inl (mem_permOrbitFinset_self σ a)
    rcases Finset.mem_image.mp hm with ⟨b, -, hcontra⟩
    exact Sum.inr_ne_inl hcontra
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective),
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inr_injective)]

/-- Restriction of a rotation system `R` to an edge-closed subset `S : Finset V`. -/
private def restrictClosedRot {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (S : Finset V) (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    GraphRotationSystem (G.induce (S : Set V)) :=
  let lift : (G.induce (S : Set V)).Dart → G.Dart :=
    fun d => ⟨(d.fst.val, d.snd.val), d.adj⟩
  let step : (G.induce (S : Set V)).Dart → (G.induce (S : Set V)).Dart :=
    fun d =>
      let r := R.rot (lift d)
      have h1 : r.fst ∈ (S : Set V) := by rw [R.rot_fst]; exact d.fst.property
      have h2 : r.snd ∈ (S : Set V) := (hclosed r.fst r.snd r.adj).mp h1
      ⟨(⟨r.fst, h1⟩, ⟨r.snd, h2⟩), r.adj⟩
  let stepInv : (G.induce (S : Set V)).Dart → (G.induce (S : Set V)).Dart :=
    fun d =>
      let r := R.rot.symm (lift d)
      have hfst : r.fst = d.fst.val := by
        have h := R.rot_fst r
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have h1 : r.fst ∈ (S : Set V) := hfst.symm ▸ d.fst.property
      have h2 : r.snd ∈ (S : Set V) := (hclosed r.fst r.snd r.adj).mp h1
      ⟨(⟨r.fst, h1⟩, ⟨r.snd, h2⟩), r.adj⟩
  { rot :=
      { toFun := step
        invFun := stepInv
        left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext
          (Subtype.ext (congrArg (fun x : G.Dart => x.fst)
            (R.rot.symm_apply_apply (lift d))))
          (Subtype.ext (congrArg (fun x : G.Dart => x.snd)
            (R.rot.symm_apply_apply (lift d)))))
        right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext
          (Subtype.ext (congrArg (fun x : G.Dart => x.fst)
            (R.rot.apply_symm_apply (lift d))))
          (Subtype.ext (congrArg (fun x : G.Dart => x.snd)
            (R.rot.apply_symm_apply (lift d))))) }
    rot_fst := fun d => Subtype.ext (R.rot_fst (lift d))
    rot_single_orbit := fun d₁ d₂ hfst => by
      have hlift_eq : (lift d₁).fst = (lift d₂).fst := congrArg Subtype.val hfst
      have horb := R.rot_single_orbit (lift d₁) (lift d₂) hlift_eq
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot (lift d₁) (lift d₂)).mp horb
      refine (mem_permOrbitFinset_iff _ d₁ d₂).mpr ⟨k, ?_⟩
      have hiter : ∀ n : ℕ, lift (step^[n] d₁) = R.rot^[n] (lift d₁) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have h1 : lift (step^[k] d₁) = lift d₂ := (hiter k).trans hk
      exact SimpleGraph.Dart.ext _ _ (Prod.ext
        (Subtype.ext (congrArg (fun x : G.Dart => x.fst) h1))
        (Subtype.ext (congrArg (fun x : G.Dart => x.snd) h1))) }

private lemma isoCount_induce_of_closed {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T)) :
    (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ T).card =
      isoCount (G.induce (T : Set V)) :=
  Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).right.right⟩)
    (fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w h =>
      (Finset.mem_filter.mp hv).right.left w.val h⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun v hv => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun w h => (Finset.mem_filter.mp hv).right ⟨w, (hT v.val w h).mp v.property⟩ h,
       v.property⟩⟩, Subtype.ext rfl⟩)

private lemma induce_reachable_iff_of_closed {V : Type u} {G : SimpleGraph V}
    (T : Finset V) (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T))
    (u v : ↥(T : Set V)) :
    (G.induce (T : Set V)).Reachable u v ↔ G.Reachable u.val v.val := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hab _ ih => exact (SimpleGraph.Adj.reachable (G := G) hab).trans ih
  · rintro ⟨w⟩
    have hgen : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ (T : Set V)) (hb : b ∈ (T : Set V)),
        (G.induce (T : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac _ ih =>
        intro ha hb
        have hc : c ∈ (T : Set V) := (hT a c hac).mp ha
        exact (SimpleGraph.Adj.reachable (G := G.induce (T : Set V))
          (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac).trans (ih hc hb)
    exact hgen w u.property v.property

private lemma compFinset_induce_of_closed {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T)) (u : ↥(T : Set V)) :
    (compFinset (G.induce (T : Set V)) u).image Subtype.val = compFinset G u.val := by
  have hreach_T : ∀ {a b : V}, G.Reachable a b → (a ∈ T ↔ b ∈ T) := by
    intro a b ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hab _ ih => exact (hT _ _ hab).trans ih
  ext v
  rw [Finset.mem_image, mem_compFinset_iff_reachable]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (induce_reachable_iff_of_closed T hT u w).mp ((mem_compFinset_iff_reachable _ u w).mp hw)
  · intro h
    have hv : v ∈ (T : Set V) := (hreach_T h).mp u.property
    exact ⟨⟨v, hv⟩, (mem_compFinset_iff_reachable _ u ⟨v, hv⟩).mpr
      ((induce_reachable_iff_of_closed T hT u ⟨v, hv⟩).mpr h), rfl⟩

private lemma compFinset_closed {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ∀ u v : V, G.Adj u v → (u ∈ compFinset G v₀ ↔ v ∈ compFinset G v₀) := fun u v huv => by
  simp only [mem_compFinset_iff_reachable]
  exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩

private lemma connected_induce_compFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (G.induce ((compFinset G v₀ : Finset V) : Set V)).Connected := by
  have hv₀ : v₀ ∈ ((compFinset G v₀ : Finset V) : Set V) :=
    (mem_compFinset_iff_reachable G v₀ v₀).mpr (SimpleGraph.Reachable.refl _)
  have : Nonempty ↥((compFinset G v₀ : Finset V) : Set V) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => (induce_reachable_iff_of_closed (compFinset G v₀)
    (compFinset_closed G v₀) a b).mpr ?_⟩
  have ha : G.Reachable v₀ a.val := (mem_compFinset_iff_reachable G v₀ a.val).mp a.property
  have hb : G.Reachable v₀ b.val := (mem_compFinset_iff_reachable G v₀ b.val).mp b.property
  exact ha.symm.trans hb

/-- Splitting a graph and rotation system along an edge-closed finset `S` adds `V, E, c, F, g`
additively. -/
private lemma split_closed_subset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (S : Finset V) (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    let G₁ := G.induce (S : Set V)
    let G₂ := G.induce ((Sᶜ : Finset V) : Set V)
    let R₁ := restrictClosedRot R S hclosed
    let R₂ := restrictClosedRot R Sᶜ (fun u v h => by
      simp only [Finset.mem_compl]; exact not_congr (hclosed u v h))
    Fintype.card V = Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V) ∧
    G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card ∧
    graphCompCount G = graphCompCount G₁ + graphCompCount G₂ ∧
    faceCount R = faceCount R₁ + faceCount R₂ ∧
    eulerGenus R = eulerGenus R₁ + eulerGenus R₂ := by
  intro G₁ G₂ R₁ R₂
  have hclosedC : ∀ u v : V, G.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun u v h => by
    simp only [Finset.mem_compl]; exact not_congr (hclosed u v h)
  have hV : Fintype.card V =
      Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.card_add_card_compl S).symm
  let eD : G₁.Dart ⊕ G₂.Dart ≃ G.Dart :=
    { toFun := fun s => match s with
        | Sum.inl d => ⟨(d.fst.val, d.snd.val), d.adj⟩
        | Sum.inr d => ⟨(d.fst.val, d.snd.val), d.adj⟩
      invFun := fun d =>
        if hp : d.fst ∈ S then
          Sum.inl ⟨(⟨d.fst, hp⟩, ⟨d.snd, (hclosed _ _ d.adj).mp hp⟩), d.adj⟩
        else
          have hpC : d.fst ∈ Sᶜ := Finset.mem_compl.mpr hp
          Sum.inr ⟨(⟨d.fst, hpC⟩, ⟨d.snd, (hclosedC _ _ d.adj).mp hpC⟩), d.adj⟩
      left_inv := fun s => by
        rcases s with d | d
        · have hp : d.fst.val ∈ S := d.fst.property
          simp only [dite_eq_left hp]
        · have hp : d.fst.val ∉ S := Finset.mem_compl.mp d.fst.property
          simp only [dite_eq_right hp]
      right_inv := fun d => by
        by_cases hp : d.fst ∈ S <;> simp [hp] }
  have hcardD : Fintype.card (G.Dart) =
      Fintype.card (G₁.Dart) + Fintype.card (G₂.Dart) := by
    rw [← Fintype.card_congr eD, Fintype.card_sum]
  have hE : G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
    have h0 := (rotationSystem_basic_and_bridge_laws G).right.right.left
    have h1 := (rotationSystem_basic_and_bridge_laws G₁).right.right.left
    have h2 := (rotationSystem_basic_and_bridge_laws G₂).right.right.left
    omega
  have hface_conj :
      faceNext R = eD.permCongr (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂)) := by
    refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
    by_cases hp : d.fst ∈ S
    · change (R.rot d.symm).toProd =
        (eD (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂) (eD.symm d))).toProd
      simp only [eD, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dite_eq_left hp]
      rfl
    · change (R.rot d.symm).toProd =
        (eD (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂) (eD.symm d))).toProd
      simp only [eD, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dite_eq_right hp]
      rfl
  have horb : permOrbitCount (faceNext R) =
      permOrbitCount (faceNext R₁) + permOrbitCount (faceNext R₂) := by
    rw [hface_conj, permOrbitCount_permCongr, permOrbitCount_sumCongr]
  have hiso : isoCount G = isoCount G₁ + isoCount G₂ := by
    have hsplit_f : (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w) =
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ S) ∪
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ Sᶜ) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
      tauto
    have hdisj_f : Disjoint
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ S)
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ Sᶜ) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).right.right
        (Finset.mem_filter.mp h1).right.right
    change (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w).card = isoCount G₁ + isoCount G₂
    rw [hsplit_f, Finset.card_union_of_disjoint hdisj_f,
      isoCount_induce_of_closed G S hclosed, isoCount_induce_of_closed G Sᶜ hclosedC]
  have hF : faceCount R = faceCount R₁ + faceCount R₂ := by
    change permOrbitCount (faceNext R) + isoCount G =
      (permOrbitCount (faceNext R₁) + isoCount G₁) + (permOrbitCount (faceNext R₂) + isoCount G₂)
    omega
  have hreach_S : ∀ {u v : V}, G.Reachable u v → (u ∈ S ↔ v ∈ S) := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hab _ ih => exact (hclosed _ _ hab).trans ih
  have hC : graphCompCount G = graphCompCount G₁ + graphCompCount G₂ := by
    unfold graphCompCount
    let S₁ := ((Finset.univ : Finset ↥(S : Set V)).image (compFinset G₁)).image
      (Finset.image Subtype.val)
    let S₂ := ((Finset.univ : Finset ↥((Sᶜ : Finset V) : Set V)).image (compFinset G₂)).image
      (Finset.image Subtype.val)
    have hcomp1 := compFinset_induce_of_closed G S hclosed
    have hcomp2 := compFinset_induce_of_closed G Sᶜ hclosedC
    have hunion : (Finset.univ : Finset V).image (compFinset G) = S₁ ∪ S₂ := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hp : u ∈ S
        · left; exact ⟨compFinset G₁ ⟨u, hp⟩, ⟨⟨u, hp⟩, rfl⟩, hcomp1 ⟨u, hp⟩⟩
        · have hpC : u ∈ Sᶜ := Finset.mem_compl.mpr hp
          right; exact ⟨compFinset G₂ ⟨u, hpC⟩, ⟨⟨u, hpC⟩, rfl⟩, hcomp2 ⟨u, hpC⟩⟩
      · rintro (⟨C₀, ⟨u, rfl⟩, rfl⟩ | ⟨C₀, ⟨u, rfl⟩, rfl⟩)
        · exact ⟨u.val, (hcomp1 u).symm⟩
        · exact ⟨u.val, (hcomp2 u).symm⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      rcases Finset.mem_image.mp hC1 with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.mp hC₁ with ⟨u, -, rfl⟩
      rcases Finset.mem_image.mp hC2 with ⟨C₂, hC₂, heq⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v, -, rfl⟩
      rw [hcomp1 u] at heq
      rw [hcomp2 v] at heq
      have hu_in : u.val ∈ compFinset G v.val :=
        heq.symm ▸ (mem_compFinset_iff_reachable G u.val u.val).mpr (SimpleGraph.Reachable.refl _)
      exact Finset.mem_compl.mp v.property
        ((hreach_S ((mem_compFinset_iff_reachable G v.val u.val).mp hu_in)).mpr u.property)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective),
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective)]
  have he0 := (euler_poincare_and_deleteEdge_laws R).right.right.left
  have he1 : Fintype.card ↥(S : Set V) + faceCount R₁ + 2 * eulerGenus R₁ =
      G₁.edgeFinset.card + 2 * graphCompCount G₁ :=
    (euler_poincare_and_deleteEdge_laws R₁).right.right.left
  have he2 : Fintype.card ↥((Sᶜ : Finset V) : Set V) + faceCount R₂ + 2 * eulerGenus R₂ =
      G₂.edgeFinset.card + 2 * graphCompCount G₂ :=
    (euler_poincare_and_deleteEdge_laws R₂).right.right.left
  exact ⟨hV, hE, hC, hF, by omega⟩

private lemma three_le_face_card_of_connected {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∀ O ∈ dartFaceSet R, 3 ≤ O.card := by
  intro O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  let d₁ := faceNext R d
  let d₂ := faceNext R d₁
  have hd_ne_d1 : d ≠ d₁ := by
    intro h
    have hfst : d₁.fst = d.snd := by
      change (R.rot (SimpleGraph.Dart.symm d)).fst = d.snd; rw [R.rot_fst]; rfl
    exact G.ne_of_adj d.adj ((congrArg (fun x : G.Dart => x.fst) h).trans hfst)
  have hd_mem : d ∈ permOrbitFinset (faceNext R) d := mem_permOrbitFinset_self _ _
  have hd1_mem : d₁ ∈ permOrbitFinset (faceNext R) d :=
    (mem_permOrbitFinset_iff (faceNext R) d d₁).mpr ⟨1, rfl⟩
  have hd2_mem : d₂ ∈ permOrbitFinset (faceNext R) d :=
    (mem_permOrbitFinset_iff (faceNext R) d d₂).mpr ⟨2, rfl⟩
  have hd1_ne_d2 : d₁ ≠ d₂ := fun h => hd_ne_d1 ((faceNext R).injective h)
  have hd_ne_d2 : d ≠ d₂ := by
    intro h
    have hfst1 : d₁.fst = d.snd := by
      change (R.rot (SimpleGraph.Dart.symm d)).fst = d.snd; rw [R.rot_fst]; rfl
    have hfst2 : d₂.fst = d₁.snd := by
      change (R.rot (SimpleGraph.Dart.symm d₁)).fst = d₁.snd; rw [R.rot_fst]; rfl
    have hsnd1 : d₁.snd = d.fst := by
      rw [← hfst2, ← h]
    have hd1_eq_rev : d₁ = d.symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext hfst1 hsnd1)
    have hrot_rev : R.rot (SimpleGraph.Dart.symm d) = SimpleGraph.Dart.symm d := hd1_eq_rev
    have hrot_d : R.rot d = d := by
      have h1 : faceNext R (SimpleGraph.Dart.symm d) = d := by
        rw [← hd1_eq_rev]; exact h.symm
      change R.rot (SimpleGraph.Dart.symm (SimpleGraph.Dart.symm d)) = d at h1
      have hrev2 : d.symm.symm = d := SimpleGraph.Dart.symm_symm d
      rwa [hrev2] at h1
    have hdeg1 : ∀ (e : G.Dart), R.rot e = e → ∀ c : V, G.Adj e.fst c → c = e.snd := by
      intro e hfix c hac
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot e ⟨(e.fst, c), hac⟩).mp
        (R.rot_single_orbit e ⟨(e.fst, c), hac⟩ rfl)
      have hfixk : ∀ n : ℕ, R.rot^[n] e = e := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, hfix]
      rw [hfixk k] at hk
      exact (congrArg (fun z : G.Dart => z.snd) hk).symm
    have hsub : ∀ x : V, x = d.fst ∨ x = d.snd := by
      intro x
      obtain ⟨p⟩ := hconn d.fst x
      have hgen : ∀ {a b : V} (q : G.Walk a b),
          (a = d.fst ∨ a = d.snd) → b = d.fst ∨ b = d.snd := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha
          apply ih
          rcases ha with rfl | rfl
          · exact Or.inr (hdeg1 d hrot_d c hac)
          · exact Or.inl (hdeg1 d.symm hrot_rev c hac)
      exact hgen p (Or.inl rfl)
    have hle2 : Fintype.card V ≤ 2 := by
      have hsub_u : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := by
        intro x _
        rcases hsub x with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub_u).trans (Finset.card_le_two)
    omega
  have hsub3 : ({d, d₁, d₂} : Finset (G.Dart)) ⊆ permOrbitFinset (faceNext R) d := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hd_mem
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hd1_mem
      · rw [Finset.mem_singleton.mp hx]; exact hd2_mem
  have hcard3 : ({d, d₁, d₂} : Finset (G.Dart)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd_ne_d1, hd_ne_d2]), Finset.card_pair hd1_ne_d2]
  exact hcard3 ▸ Finset.card_le_card hsub3

private lemma four_le_face_card_of_cliqueFree_three {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (htri : G.CliqueFree 3) :
    ∀ O ∈ dartFaceSet R, 4 ≤ O.card := by
  intro O hO
  have hge3 : 3 ≤ O.card := three_le_face_card_of_connected R hconn hcard O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  by_contra hlt
  have hcard3 : (permOrbitFinset (faceNext R) d).card = 3 := by omega
  let d₁ := faceNext R d
  let d₂ := faceNext R d₁
  let d₃ := faceNext R d₂
  have hfst1 : d₁.fst = d.snd := by
    change (R.rot (SimpleGraph.Dart.symm d)).fst = d.snd; rw [R.rot_fst]; rfl
  have hfst2 : d₂.fst = d₁.snd := by
    change (R.rot (SimpleGraph.Dart.symm d₁)).fst = d₁.snd; rw [R.rot_fst]; rfl
  have hfst3 : d₃.fst = d₂.snd := by
    change (R.rot (SimpleGraph.Dart.symm d₂)).fst = d₂.snd; rw [R.rot_fst]; rfl
  have hd_ne_d1 : d ≠ d₁ := fun h =>
    G.ne_of_adj d.adj ((congrArg (fun x : G.Dart => x.fst) h).trans hfst1)
  have hd1_ne_d2 : d₁ ≠ d₂ := fun h => hd_ne_d1 ((faceNext R).injective h)
  have hd_ne_d2 : d ≠ d₂ := by
    intro h
    have hsub2 : permOrbitFinset (faceNext R) d ⊆ {d, d₁} := by
      intro x hx
      obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) d x).mp hx
      have hev : ∀ n : ℕ, (faceNext R)^[n] d = if n % 2 = 0 then d else d₁ := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          by_cases h2 : n % 2 = 0
          · have h2' : (n + 1) % 2 ≠ 0 := by omega
            simp [h2, h2', d₁]
          · have h2' : (n + 1) % 2 = 0 := by omega
            simp [h2, h2', ← h, d₂]
      rw [hev k]
      split_ifs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have := (Finset.card_le_card hsub2).trans Finset.card_le_two
    omega
  have hset_eq : ({d, d₁, d₂} : Finset (G.Dart)) = permOrbitFinset (faceNext R) d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_permOrbitFinset_self _ _
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (mem_permOrbitFinset_iff (faceNext R) d d₁).mpr ⟨1, rfl⟩
        · rw [Finset.mem_singleton.mp hx]
          exact (mem_permOrbitFinset_iff (faceNext R) d d₂).mpr ⟨2, rfl⟩
    · rw [Finset.card_insert_of_notMem (by simp [hd_ne_d1, hd_ne_d2]), Finset.card_pair hd1_ne_d2,
        hcard3]
  have hd3_in : d₃ ∈ ({d, d₁, d₂} : Finset (G.Dart)) :=
    hset_eq.symm ▸ (mem_permOrbitFinset_iff (faceNext R) d d₃).mpr ⟨3, rfl⟩
  have hd3_eq_d : d₃ = d := by
    rcases Finset.mem_insert.mp hd3_in with h | hd3_in
    · exact h
    · rcases Finset.mem_insert.mp hd3_in with h | hd3_in
      · exact absurd ((faceNext R).injective h) hd_ne_d2.symm
      · exact absurd ((faceNext R).injective ((faceNext R).injective
          (Finset.mem_singleton.mp hd3_in))) hd_ne_d1.symm
  let a := d.fst
  let b := d.snd
  let c := d₁.snd
  have hab : G.Adj a b := d.adj
  have hbc : G.Adj b c := by
    have h := d₁.adj
    rwa [hfst1] at h
  have hca : G.Adj c a := by
    have h2fst : d₂.fst = c := hfst2
    have h2snd : d₂.snd = a := by rw [← hfst3, hd3_eq_d]
    have h := d₂.adj
    rwa [h2fst, h2snd] at h
  have hclique : G.IsNClique 3 ({a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]),
        Finset.card_pair (G.ne_of_adj hbc)]
  exact htri {a, b, c} hclique

private lemma connected_face_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (k : ℕ) (hge : ∀ O ∈ dartFaceSet R, k ≤ O.card) :
    faceCount R = (dartFaceSet R).card ∧
    k * faceCount R ≤ 2 * G.edgeFinset.card ∧
    Fintype.card V + faceCount R + 2 * eulerGenus R = G.edgeFinset.card + 2 := by
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun v => by
    have hne : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {v} from
        fun x _ => Finset.mem_singleton.mpr (hall x))
      rw [Finset.card_univ, Finset.card_singleton] at this
      omega
    obtain ⟨w, hwv⟩ := hne
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hwv
    | cons hadj _ => exact ⟨_, hadj⟩
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
  have hsumF : ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card :=
    (hbasic.right.right.right R).left
  have hF_eq : faceCount R = (dartFaceSet R).card :=
    (hbasic.right.right.right R).right hiso0
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  have hkF : k * faceCount R ≤ 2 * G.edgeFinset.card := by
    rw [hF_eq, ← hsumF]
    calc k * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, k := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ O ∈ dartFaceSet R, O.card := Finset.sum_le_sum hge
  exact ⟨hF_eq, hkF, by omega⟩

private lemma connected_genus_edge_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * eulerGenus R ∧
    (G.edgeFinset.card + 6 = 3 * Fintype.card V + 6 * eulerGenus R ↔
      ∀ O ∈ dartFaceSet R, O.card = 3) := by
  have hge3 : ∀ O ∈ dartFaceSet R, 3 ≤ O.card := three_le_face_card_of_connected R hconn hcard
  have ⟨hF_eq, h3F, heuler⟩ := connected_face_lower_bound R hconn (by omega) 3 hge3
  have hsumF : ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card :=
    ((rotationSystem_basic_and_bridge_laws G).right.right.right R).left
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq O hO
    have hsum_eq : ∑ O' ∈ dartFaceSet R, 3 = ∑ O' ∈ dartFaceSet R, O'.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hF_eq, hsumF]
      omega
    by_contra hne3
    have hgt3 : 3 < O.card := lt_of_le_of_ne (hge3 O hO) (Ne.symm hne3)
    have hlt := Finset.sum_lt_sum hge3 ⟨O, hO, hgt3⟩
    omega
  · intro hall
    have h3F_eq : 3 * faceCount R = 2 * G.edgeFinset.card := by
      rw [hF_eq, ← hsumF]
      calc 3 * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ O ∈ dartFaceSet R, O.card := Finset.sum_congr rfl fun O hO => (hall O hO).symm
    omega

private lemma connected_planar_cliqueFree_edge_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hplan : eulerGenus R = 0)
    (hcard : 3 ≤ Fintype.card V) (htri : G.CliqueFree 3) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  have ⟨_, h4F, heuler⟩ := connected_face_lower_bound R hconn (by omega) 4
    (four_le_face_card_of_cliqueFree_three R hconn hcard htri)
  omega

private lemma planar_all_card_bounds :
    ∀ c : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G),
      graphCompCount G = c → eulerGenus R = 0 →
      (Fintype.card V ≤ 1 → G.edgeFinset.card = 0) ∧
      (Fintype.card V = 2 → G.edgeFinset.card ≤ 1) ∧
      (3 ≤ Fintype.card V →
        G.edgeFinset.card ≤ 3 * Fintype.card V - 6 ∧
        (G.edgeFinset.card = 3 * Fintype.card V - 6 ↔
          G.Connected ∧ ∀ O ∈ dartFaceSet R, O.card = 3)) ∧
      (3 ≤ Fintype.card V → G.CliqueFree 3 → G.edgeFinset.card ≤ 2 * Fintype.card V - 4) := by
  intro c
  induction c with
  | zero =>
    intro V _ _ G _ R hc0 _
    have hV0 : Fintype.card V = 0 := by
      by_contra hne
      have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hne
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have h1 : 1 ≤ graphCompCount G :=
        Finset.card_pos.mpr ⟨compFinset G v₀, Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩⟩
      omega
    have hE0 : G.edgeFinset.card = 0 := by
      have := G.card_edgeFinset_le_card_choose_two
      rw [hV0] at this; exact Nat.eq_zero_of_le_zero this
    exact ⟨fun _ => hE0, fun h => by omega, fun h => by omega, fun h _ => by omega⟩
  | succ c ih =>
    intro V _ _ G _ R hc hplan
    have hle1 : Fintype.card V ≤ 1 → G.edgeFinset.card = 0 := fun hV1 => by
      have hch := G.card_edgeFinset_le_card_choose_two
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV1 with h0 | h1
      · rw [h0] at hch; exact Nat.eq_zero_of_le_zero hch
      · rw [h1] at hch; exact Nat.eq_zero_of_le_zero hch
    have hle2 : Fintype.card V = 2 → G.edgeFinset.card ≤ 1 := fun hV2 => by
      have hch := G.card_edgeFinset_le_card_choose_two
      rw [hV2] at hch; exact hch
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · have hconn : G.Connected := (rotationSystem_basic_and_bridge_laws G).right.left.mp hc
      refine ⟨hle1, hle2, fun hV3 => ?_, fun hV3 htri => ?_⟩
      · have ⟨hbd, hiff⟩ := connected_genus_edge_bound R hconn hV3
        rw [hplan, mul_zero, add_zero] at hbd hiff
        refine ⟨by omega, ?_⟩
        constructor
        · intro heq; exact ⟨hconn, hiff.mp (by omega)⟩
        · rintro ⟨-, hall⟩; have := hiff.mpr hall; omega
      · have hbd := connected_planar_cliqueFree_edge_bound R hconn hplan hV3 htri
        omega
    · have hnot_conn : ¬ G.Connected := fun h => by
        have := (rotationSystem_basic_and_bridge_laws G).right.left.mpr h
        omega
      have hVpos : 0 < Fintype.card V := by
        by_contra h0
        have hV0 : Fintype.card V = 0 := by omega
        have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
        have hc0 : graphCompCount G = 0 := by simp [graphCompCount]
        omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
      let S : Finset V := compFinset G v₀
      have hclosed := compFinset_closed G v₀
      have hsp := split_closed_subset R S hclosed
      let G₁ := G.induce (S : Set V)
      let G₂ := G.induce ((Sᶜ : Finset V) : Set V)
      let R₁ := restrictClosedRot R S hclosed
      let R₂ := restrictClosedRot R Sᶜ (fun u v h => by
        simp only [Finset.mem_compl]; exact not_congr (hclosed u v h))
      have hV_eq : Fintype.card V =
          Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V) := hsp.left
      have hE_eq : G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := hsp.right.left
      have hC_eq : graphCompCount G = graphCompCount G₁ + graphCompCount G₂ := hsp.right.right.left
      have hg_eq : eulerGenus R = eulerGenus R₁ + eulerGenus R₂ := hsp.right.right.right.right
      have hG₁_conn : G₁.Connected := connected_induce_compFinset G v₀
      have hC₁ : graphCompCount G₁ = 1 :=
        (rotationSystem_basic_and_bridge_laws G₁).right.left.mpr hG₁_conn
      have hC₂ : graphCompCount G₂ = c := by omega
      have hplan₁ : eulerGenus R₁ = 0 := by omega
      have hplan₂ : eulerGenus R₂ = 0 := by omega
      have hV₁_pos : 1 ≤ Fintype.card ↥(S : Set V) :=
        Fintype.card_pos_iff.mpr hG₁_conn.nonempty
      have hV₂_pos : 1 ≤ Fintype.card ↥((Sᶜ : Finset V) : Set V) := by
        by_contra h0
        have hV20 : Fintype.card ↥((Sᶜ : Finset V) : Set V) = 0 := by omega
        have hE2 : IsEmpty ↥((Sᶜ : Finset V) : Set V) := Fintype.card_eq_zero_iff.mp hV20
        have hc20 : graphCompCount G₂ = 0 := by simp [graphCompCount]
        omega
      have hih₂ := ih G₂ R₂ hC₂ hplan₂
      have hE₁_1 : Fintype.card ↥(S : Set V) ≤ 1 → G₁.edgeFinset.card = 0 := fun h1 => by
        have hch := G₁.card_edgeFinset_le_card_choose_two
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h <;>
          (rw [h] at hch; exact Nat.eq_zero_of_le_zero hch)
      have hE₁_2 : Fintype.card ↥(S : Set V) = 2 → G₁.edgeFinset.card ≤ 1 := fun h2 => by
        have hch := G₁.card_edgeFinset_le_card_choose_two; rw [h2] at hch; exact hch
      have hcomb : ∀ a : ℕ, 2 ≤ a →
          (3 ≤ Fintype.card ↥(S : Set V) →
            G₁.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥(S : Set V)) →
          (3 ≤ Fintype.card ↥((Sᶜ : Finset V) : Set V) →
            G₂.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥((Sᶜ : Finset V) : Set V)) →
          3 ≤ Fintype.card V → G.edgeFinset.card < a * Fintype.card V - 2 * a := by
        intro a ha h3₁ h3₂ hV3
        set n₁ := Fintype.card ↥(S : Set V)
        set n₂ := Fintype.card ↥((Sᶜ : Finset V) : Set V)
        set e₁ := G₁.edgeFinset.card
        set e₂ := G₂.edgeFinset.card
        suffices h : e₁ + e₂ + 2 * a < a * (n₁ + n₂) by
          rw [hE_eq, hV_eq]; omega
        rw [Nat.mul_add]
        rcases (by omega : n₁ = 1 ∨ n₁ = 2 ∨ 3 ≤ n₁) with h1 | h1 | h1 <;>
        rcases (by omega : n₂ = 1 ∨ n₂ = 2 ∨ 3 ≤ n₂) with h2 | h2 | h2
        · omega
        · have := hE₁_1 (by omega); have := hih₂.right.left h2; rw [h1, h2]; omega
        · have := hE₁_1 (by omega); have := h3₂ h2; rw [h1]; omega
        · have := hE₁_2 h1; have := hih₂.left (by omega); rw [h1, h2]; omega
        · have := hE₁_2 h1; have := hih₂.right.left h2; rw [h1, h2]; omega
        · have := hE₁_2 h1; have := h3₂ h2; rw [h1]; omega
        · have := h3₁ h1; have := hih₂.left (by omega); rw [h2]; omega
        · have := h3₁ h1; have := hih₂.right.left h2; rw [h2]; omega
        · have := h3₁ h1; have := h3₂ h2; omega
      refine ⟨hle1, hle2, fun hV3 => ?_, fun hV3 htri => ?_⟩
      · have hstrict : G.edgeFinset.card < 3 * Fintype.card V - 6 :=
          hcomb 3 (by decide)
            (fun h3 => by
              have hbd := (connected_genus_edge_bound R₁ hG₁_conn h3).left
              rw [hplan₁, mul_zero, add_zero] at hbd; omega)
            (fun h3 => by have := (hih₂.right.right.left h3).left; omega) hV3
        exact ⟨le_of_lt hstrict, ⟨fun heq => by omega, fun ⟨hc', _⟩ => absurd hc' hnot_conn⟩⟩
      · have htri_ind : ∀ T : Finset V, (G.induce (T : Set V)).CliqueFree 3 := fun T s hs => by
          obtain ⟨hcl, hsc⟩ := hs
          exact htri (s.image Subtype.val) ⟨fun x hx y hy hxy => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
            exact hcl ha hb (fun h => hxy (congrArg Subtype.val h)),
            by rw [Finset.card_image_of_injective s Subtype.val_injective, hsc]⟩
        exact le_of_lt (hcomb 2 (by decide)
          (fun h3 => connected_planar_cliqueFree_edge_bound R₁ hG₁_conn hplan₁ h3 (htri_ind S))
          (fun h3 => by have := hih₂.right.right.right h3 (htri_ind Sᶜ); omega) hV3)

/-- Bounded-genus edge inequality (`E ≤ 3 V + 6 g - 6` for `g ≥ 1`), planar sparsity (`E ≤ 3 V - 6`
for `V ≥ 3` with equality iff `G` is a connected planar triangulation), triangle-free / bipartite
planar bound (`E ≤ 2 V - 4` for `V ≥ 3`), and planar minimum-degree `≤ 5` theorem. -/
theorem planar_and_genus_edge_and_degree_bounds {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ R : GraphRotationSystem G, eulerGenus R = 0 → 3 ≤ Fintype.card V →
      G.edgeFinset.card ≤ 3 * Fintype.card V - 6 ∧
      (G.edgeFinset.card = 3 * Fintype.card V - 6 ↔
        G.Connected ∧ ∀ O ∈ dartFaceSet R, O.card = 3)) ∧
    (IsCombPlanar G → 3 ≤ Fintype.card V → G.CliqueFree 3 →
      G.edgeFinset.card ≤ 2 * Fintype.card V - 4) ∧
    (IsCombPlanar G → 1 ≤ Fintype.card V → ∃ v : V, G.degree v ≤ 5) ∧
    (∀ (R : GraphRotationSystem G) (g : ℕ), 1 ≤ g → eulerGenus R ≤ g →
      G.Connected → 3 ≤ Fintype.card V →
      G.edgeFinset.card ≤ 3 * Fintype.card V + 6 * (g - 1)) := by
  refine ⟨fun R hplan hV3 =>
      (planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.left hV3,
    fun ⟨R, hplan⟩ hV3 htri =>
      (planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.right hV3 htri,
    fun ⟨R, hplan⟩ hV1 => ?_, fun R g hg1 hgle hconn hV3 => ?_⟩
  · by_cases hV3 : 3 ≤ Fintype.card V
    · have hE :=
        ((planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.left hV3).left
      by_contra hall
      push Not at hall
      have h6 : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
        calc 6 * Fintype.card V = ∑ _v : V, 6 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hall v
      have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      omega
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hdeg_lt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
      exact ⟨v₀, by omega⟩
  · have ⟨hbd, _⟩ := connected_genus_edge_bound R hconn hV3
    omega

end PlanarAndGenusBounds

/-! #### Fast explicit cycle-cover verification for finite rotation systems -/

section CycleCoverTools

private def listNextElem {α : Type*} [DecidableEq α] : List α → α → α → α
  | [], _, w => w
  | [a], hd, w => if a = w then hd else w
  | a :: b :: rest, hd, w => if a = w then b else listNextElem (b :: rest) hd w

private def listCyclicNext {α : Type*} [DecidableEq α] (l : List α) (w : α) : α :=
  match l with
  | [] => w
  | hd :: _ => listNextElem l hd w

private def listCyclicPrev {α : Type*} [DecidableEq α] (l : List α) (w : α) : α :=
  listCyclicNext l.reverse w

private def rotOfNext_aux {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (bound : ℕ) (nxt prv : V → V → V)
    (hnxt_adj : ∀ u v, G.Adj u v → G.Adj u (nxt u v))
    (hprv_adj : ∀ u v, G.Adj u v → G.Adj u (prv u v))
    (hleft : ∀ u v, G.Adj u v → prv u (nxt u v) = v)
    (hright : ∀ u v, G.Adj u v → nxt u (prv u v) = v)
    (horb : ∀ u v w, G.Adj u v → G.Adj u w →
      ∃ k < bound, (nxt u)^[k] v = w) :
    GraphRotationSystem G :=
  { rot :=
      { toFun := fun d => ⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩
        invFun := fun d => ⟨(d.fst, prv d.fst d.snd), hprv_adj _ _ d.adj⟩
        left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hleft _ _ d.adj))
        right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hright _ _ d.adj)) }
    rot_fst := fun _ => rfl
    rot_single_orbit := fun d₁ d₂ hfst => by
      have hiter : ∀ k : ℕ,
          (fun d : G.Dart =>
            (⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩ : G.Dart))^[k]
            d₁ =
          ⟨(d₁.fst, (nxt d₁.fst)^[k] d₁.snd),
            by
              induction k with
              | zero => exact d₁.adj
              | succ m ihm =>
                rw [Function.iterate_succ_apply']; exact hnxt_adj _ _ ihm⟩ := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm]
          apply SimpleGraph.Dart.ext; apply Prod.ext <;> simp [Function.iterate_succ_apply']
      have hadj2 : G.Adj d₁.fst d₂.snd := hfst ▸ d₂.adj
      obtain ⟨k, _, hk⟩ := horb d₁.fst d₁.snd d₂.snd d₁.adj hadj2
      refine (mem_permOrbitFinset_iff _ d₁ d₂).mpr ⟨k, ?_⟩
      change (fun d : G.Dart =>
        (⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩ : G.Dart))^[k] d₁ = d₂
      rw [hiter k]
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hk) }

private def cyclePairs {α : Type*} : List α → List (α × α)
  | [] => []
  | hd :: tl => go hd (hd :: tl)
where
  go (hd : α) : List α → List (α × α)
    | [] => []
    | [a] => [(a, hd)]
    | a :: b :: rest => (a, b) :: go hd (b :: rest)

private lemma cyclePairs_length {α : Type*} (l : List α) : (cyclePairs l).length = l.length := by
  cases l with
  | nil => rfl
  | cons hd tl =>
    change (cyclePairs.go hd (hd :: tl)).length = (hd :: tl).length
    suffices ∀ xs : List α, (cyclePairs.go hd xs).length = xs.length from this (hd :: tl)
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' => simp [cyclePairs.go, ih]

private def validFaceCycleBool {V : Type u} [DecidableEq V]
    (facePair : V × V → V × V) (c : List V) : Bool :=
  let ps := cyclePairs c
  match ps with
  | [] => false
  | hd :: _ =>
    let rec check : List (V × V) → Bool
      | [] => true
      | [p] => decide (facePair p = hd)
      | p :: q :: rest => decide (facePair p = q) && check (q :: rest)
    check ps

private lemma validFaceCycleBool_spec {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hfp : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    {c : List V} (hval : validFaceCycleBool facePair c = true)
    (hadj : ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd) :
    ∀ p ∈ cyclePairs c,
      ∃ d₀ : G.Dart, d₀.toProd = p ∧
        (permOrbitFinset (faceNext R) d₀).image SimpleGraph.Dart.toProd =
          (cyclePairs c).toFinset := by
  let ps := cyclePairs c
  have hps_ne : ps ≠ [] := by
    intro h
    have hc0 : cyclePairs c = [] := h
    simp only [validFaceCycleBool, hc0] at hval
    exact Bool.noConfusion hval
  cases hps_eq : ps with
  | nil => exact absurd hps_eq hps_ne
  | cons hd tl =>
    have hcheck : validFaceCycleBool.check facePair hd (hd :: tl) = true := by
      simpa only [validFaceCycleBool, ps, hps_eq] using hval
    have hstep_all : ∀ {xs : List (V × V)},
        validFaceCycleBool.check facePair hd xs = true →
        ∀ (i : ℕ) (hi : i < xs.length),
          facePair xs[i] = if h : i + 1 < xs.length then xs[i + 1] else hd := by
      intro xs
      induction xs with
      | nil => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
      | cons a rest ih =>
        cases rest with
        | nil =>
          intro hchk i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [validFaceCycleBool.check, decide_eq_true_eq] at hchk
          simpa using hchk
        | cons b rest' =>
          intro hchk i hi
          simp only [validFaceCycleBool.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · simp [hchk.left]
          · have hi' : i - 1 < (b :: rest').length := by simp at hi ⊢; omega
            have hrec := ih hchk.right (i - 1) hi'
            have hidx : (a :: b :: rest')[i] = (b :: rest')[i - 1] := by
              cases i with
              | zero => omega
              | succ m => rfl
            rw [hidx, hrec]
            by_cases h1 : i + 1 < (a :: b :: rest').length
            · have h2 : i - 1 + 1 < (b :: rest').length := by simp at h1 ⊢; omega
              rw [dite_eq_left h2, dite_eq_left h1]
              cases i with
              | zero => omega
              | succ m => rfl
            · have h2 : ¬ i - 1 + 1 < (b :: rest').length := by simp at h1 ⊢; omega
              rw [dite_eq_right h2, dite_eq_right h1]
    have hget : ∀ (i : ℕ) (hi : i < (hd :: tl).length),
        facePair (hd :: tl)[i] =
          if h : i + 1 < (hd :: tl).length then (hd :: tl)[i + 1] else hd :=
      hstep_all hcheck
    have hhd_mem : hd ∈ cyclePairs c := by
      change hd ∈ ps; rw [hps_eq]; exact List.mem_cons_self
    have hhd_adj : G.Adj hd.fst hd.snd := hadj hd hhd_mem
    let dhd : G.Dart := ⟨hd, hhd_adj⟩
    have hiter_hd : ∀ (k : ℕ) (hk : k < (hd :: tl).length),
        ((faceNext R)^[k] dhd).toProd = (hd :: tl)[k] := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm : m < (hd :: tl).length := by omega
        rw [Function.iterate_succ_apply', ← hfp, ih hm, hget m hm, dite_eq_left hk]
    have hper : ((faceNext R)^[(hd :: tl).length] dhd).toProd = hd := by
      have hlen_pos : 1 ≤ (hd :: tl).length := by simp
      have hprev : (hd :: tl).length - 1 < (hd :: tl).length := by omega
      have hsucc : (hd :: tl).length - 1 + 1 = (hd :: tl).length := by omega
      rw [← hsucc, Function.iterate_succ_apply', ← hfp, hiter_hd _ hprev, hget _ hprev]
      simp
    have hper_d : (faceNext R)^[(hd :: tl).length] dhd = dhd := SimpleGraph.Dart.ext _ _ hper
    have horb_hd :
        (permOrbitFinset (faceNext R) dhd).image SimpleGraph.Dart.toProd =
          (hd :: tl).toFinset := by
      ext q
      rw [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨d, hd_m, rfl⟩
        obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) dhd d).mp hd_m
        have hlen_pos : 0 < (hd :: tl).length := by simp
        have hmod : (faceNext R)^[k] dhd = (faceNext R)^[k % (hd :: tl).length] dhd := by
          have hdiv := (Nat.div_add_mod k (hd :: tl).length).symm
          have hfix : ∀ t : ℕ, (faceNext R)^[(hd :: tl).length * t] dhd = dhd := by
            intro t; induction t with
            | zero => rfl
            | succ t iht =>
              rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iht, hper_d]
          calc (faceNext R)^[k] dhd
              = (faceNext R)^[k % (hd :: tl).length + (hd :: tl).length * (k / (hd :: tl).length)]
                  dhd := by rw [add_comm, ← hdiv]
            _ = (faceNext R)^[k % (hd :: tl).length]
                  ((faceNext R)^[(hd :: tl).length * (k / (hd :: tl).length)] dhd) :=
                Function.iterate_add_apply ..
            _ = (faceNext R)^[k % (hd :: tl).length] dhd := by rw [hfix]
        rw [hmod, hiter_hd _ (Nat.mod_lt k hlen_pos)]
        exact List.getElem_mem _
      · intro hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        exact ⟨(faceNext R)^[i] dhd, (mem_permOrbitFinset_iff _ dhd _).mpr ⟨i, rfl⟩,
          hiter_hd i hi⟩
    intro p hp
    have hp' : p ∈ hd :: tl := hps_eq ▸ hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    refine ⟨(faceNext R)^[i] dhd, hiter_hd i hi, ?_⟩
    have hsame : permOrbitFinset (faceNext R) ((faceNext R)^[i] dhd) =
        permOrbitFinset (faceNext R) dhd :=
      permOrbitFinset_eq_of_mem ((mem_permOrbitFinset_iff _ dhd _).mpr ⟨i, rfl⟩)
    rw [hsame, horb_hd, ← hps_eq]

/-- Fast certificate lemma: if a list of vertex-cycles `cycles` consists of valid `faceNext R`
cycles whose dart pairs cover all darts of `G` with total length `Fintype.card (G.Dart)`,
then `dartFaceSet R` is in length-preserving bijection with `cycles` and
`permOrbitCount (faceNext R) = cycles.length`. -/
private lemma faceSet_of_cycle_cover {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hfp : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    (cycles : List (List V))
    (hvalid : ∀ c ∈ cycles, validFaceCycleBool facePair c = true)
    (hadj : ∀ c ∈ cycles, ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd)
    (hcover : ∀ d : G.Dart, ∃ c ∈ cycles, d.toProd ∈ cyclePairs c)
    (hsum : (cycles.map List.length).sum = Fintype.card (G.Dart)) :
    permOrbitCount (faceNext R) = cycles.length ∧
    (∀ O ∈ dartFaceSet R, ∃ c ∈ cycles, O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧
      O.card = c.length) ∧
    (∀ k : ℕ, ((dartFaceSet R).filter fun O => O.card = k).card =
      (cycles.filter fun c => decide (c.length = k)).length) := by
  let flat : List (V × V) := (cycles.map cyclePairs).flatten
  have hflat_len : flat.length = Fintype.card (G.Dart) := by
    rw [List.length_flatten, List.map_map]
    have hmap : List.length ∘ (@cyclePairs V) = List.length := funext cyclePairs_length
    rw [hmap, hsum]
  have hflat_cov :
      (Finset.univ : Finset G.Dart).image SimpleGraph.Dart.toProd ⊆ flat.toFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, -, rfl⟩
    obtain ⟨c, hc, hpc⟩ := hcover d
    rw [List.mem_toFinset]
    exact List.mem_flatten.mpr ⟨cyclePairs c, List.mem_map.mpr ⟨c, hc, rfl⟩, hpc⟩
  have hflat_card_ge : Fintype.card (G.Dart) ≤ flat.toFinset.card := by
    have h1 := Finset.card_le_card hflat_cov
    rw [Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, Finset.card_univ] at h1
    exact h1
  have hflat_nodup : flat.Nodup := by
    have hle := List.toFinset_card_le flat
    have heq : flat.toFinset.card = flat.length := by omega
    rw [← List.dedup_eq_self]
    apply List.Sublist.eq_of_length (List.dedup_sublist flat)
    have h1 := List.toFinset_card_of_nodup (List.nodup_dedup flat)
    rw [List.toFinset_dedup] at h1
    exact h1.symm.trans heq
  have hnodup_c : ∀ c ∈ cycles, (cyclePairs c).Nodup := fun c hc =>
    (List.nodup_flatten.mp hflat_nodup).left (cyclePairs c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hpw_disj : cycles.Pairwise fun c₁ c₂ =>
      Disjoint (cyclePairs c₁).toFinset (cyclePairs c₂).toFinset := by
    have hpw := (List.nodup_flatten.mp hflat_nodup).right
    rw [List.pairwise_map] at hpw
    exact hpw.imp fun h => by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact h (List.mem_toFinset.mp hp1) (List.mem_toFinset.mp hp2)
  have hcycles_ne : ∀ c ∈ cycles, ∃ p, p ∈ cyclePairs c := fun c hc => by
    have hv := hvalid c hc
    cases h : cyclePairs c with
    | nil => simp [validFaceCycleBool, h] at hv
    | cons p _ => exact ⟨p, List.mem_cons_self⟩
  have horb_of_c : ∀ c ∈ cycles,
      ∃ O ∈ dartFaceSet R,
        O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧ O.card = c.length := by
    intro c hc
    obtain ⟨p, hp⟩ := hcycles_ne c hc
    obtain ⟨d₀, -, himg⟩ :=
      validFaceCycleBool_spec R facePair hfp (hvalid c hc) (hadj c hc) p hp
    refine ⟨permOrbitFinset (faceNext R) d₀,
      Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩, himg, ?_⟩
    rw [← Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, himg,
      List.toFinset_card_of_nodup (hnodup_c c hc), cyclePairs_length]
  have hc_of_orb : ∀ O ∈ dartFaceSet R,
      ∃ c ∈ cycles,
        O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧ O.card = c.length := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
    obtain ⟨c, hc, hdc⟩ := hcover d
    obtain ⟨d₀, hd₀_val, himg⟩ :=
      validFaceCycleBool_spec R facePair hfp (hvalid c hc) (hadj c hc) d.toProd hdc
    have hd_eq : d₀ = d := SimpleGraph.Dart.ext _ _ hd₀_val
    subst hd_eq
    refine ⟨c, hc, himg, ?_⟩
    rw [← Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, himg,
      List.toFinset_card_of_nodup (hnodup_c c hc), cyclePairs_length]
  let fC : List V → Finset (V × V) := fun c => (cyclePairs c).toFinset
  have hfC_inj : (cycles.map fC).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · have hpw_ne : cycles.Pairwise fun c₁ c₂ => fC c₁ ≠ fC c₂ := by
        refine hpw_disj.imp_of_mem fun {c₁ c₂} hc₁ _ hdisj heq => ?_
        obtain ⟨p, hp⟩ := hcycles_ne c₁ hc₁
        have hp2 : p ∈ (cyclePairs c₂).toFinset := by
          change p ∈ fC c₂; rw [← heq]; exact List.mem_toFinset.mpr hp
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hp) hp2
      exact List.pairwise_iff_getElem.mp hpw_ne |> fun h => by
        intro c₁ hc₁ c₂ hc₂ heq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (h i j hi hj hlt)
        · rfl
        · exact absurd heq.symm (h j i hj hi hgt)
    · have hnodup_cy : cycles.Nodup := by
        rw [List.Nodup, List.pairwise_iff_getElem]
        intro i j hi hj hlt heq
        have hdisj := List.pairwise_iff_getElem.mp hpw_disj i j hi hj hlt
        obtain ⟨p, hp⟩ := hcycles_ne cycles[i] (List.getElem_mem hi)
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hp)
          (heq ▸ List.mem_toFinset.mpr hp)
      exact hnodup_cy
  have himg_eq :
      (dartFaceSet R).image (Finset.image SimpleGraph.Dart.toProd) = (cycles.map fC).toFinset := by
    ext S
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨O, hO, rfl⟩
      obtain ⟨c, hc, himg, -⟩ := hc_of_orb O hO
      exact ⟨c, hc, himg.symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨O, hO, himg, -⟩ := horb_of_c c hc
      exact ⟨O, hO, himg⟩
  have hcnt : permOrbitCount (faceNext R) = cycles.length := by
    change (dartFaceSet R).card = cycles.length
    rw [← Finset.card_image_of_injective _
      (Finset.image_injective SimpleGraph.Dart.toProd_injective),
      himg_eq, List.toFinset_card_of_nodup hfC_inj, List.length_map]
  refine ⟨hcnt, hc_of_orb, fun k => ?_⟩
  have hfilt_eq :
      ((dartFaceSet R).filter fun O => O.card = k).image (Finset.image SimpleGraph.Dart.toProd) =
      ((cycles.filter fun c => decide (c.length = k)).map fC).toFinset := by
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨O, ⟨hO, hcard⟩, rfl⟩
      obtain ⟨c, hc, himg, hclen⟩ := hc_of_orb O hO
      exact ⟨c, ⟨hc, hclen.symm.trans hcard⟩, himg.symm⟩
    · rintro ⟨c, ⟨hc, hclen⟩, rfl⟩
      obtain ⟨O, hO, himg, hOcard⟩ := horb_of_c c hc
      exact ⟨O, ⟨hO, hOcard.trans hclen⟩, himg⟩
  have hsub_nodup : ((cycles.filter fun c => decide (c.length = k)).map fC).Nodup :=
    hfC_inj.sublist ((List.filter_sublist).map fC)
  rw [← Finset.card_image_of_injective _ (Finset.image_injective SimpleGraph.Dart.toProd_injective),
    hfilt_eq, List.toFinset_card_of_nodup hsub_nodup, List.length_map]

end CycleCoverTools

/-! #### Nonplanarity and toroidal `g = 1` embeddings of `K_5`, `K_{3,3}`, and `K_7` -/

section ToroidalK5K33K7

/-- Explicit toroidal (`eulerGenus = 1`) rotation system for `K_5`
(`(u, v) ↦ (u, u + 2 * (v - u))`). -/
def k5ToroidalRot : GraphRotationSystem (⊤ : SimpleGraph (Fin 5)) :=
  rotOfNext_aux 4
    (fun u v => u + 2 * (v - u))
    (fun u v => u + 3 * (v - u))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit toroidal (`eulerGenus = 1`) rotation system for `K_{3, 3}` on
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
def k33ToroidalRot : GraphRotationSystem (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  rotOfNext_aux 3
    (fun u v => match u, v with
      | Sum.inl _, Sum.inr j => Sum.inr (j + 1)
      | Sum.inr _, Sum.inl i => Sum.inl (i + 1)
      | _, w => w)
    (fun u v => match u, v with
      | Sum.inl _, Sum.inr j => Sum.inr (j + 2)
      | Sum.inr _, Sum.inl i => Sum.inl (i + 2)
      | _, w => w)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- L. Heffter's (1891) `ℤ_7`-circulant `14`-triangle toroidal rotation system for `K_7`
(`(u, v) ↦ (u, u + 3(v - u))`). -/
def k7ToroidalRot : GraphRotationSystem (⊤ : SimpleGraph (Fin 7)) :=
  rotOfNext_aux 6
    (fun u v => u + 3 * (v - u))
    (fun u v => u + 5 * (v - u))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private def k5Faces : List (List (Fin 5)) :=
  [[0, 1, 4, 3], [0, 2, 3, 1], [0, 4, 1, 2], [0, 3, 2, 4], [1, 3, 4, 2]]

private def k33Faces : List (List (Fin 3 ⊕ Fin 3)) :=
  [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2],
   [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 0],
   [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]]

private def k7Faces : List (List (Fin 7)) :=
  [[0, 1, 5], [0, 3, 1], [0, 2, 3], [0, 6, 2], [0, 4, 6], [0, 5, 4], [1, 2, 6],
   [1, 4, 2], [1, 3, 4], [1, 6, 5], [2, 5, 3], [2, 4, 5], [3, 6, 4], [3, 5, 6]]

private lemma uniform_faces_of_cycle_cover {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hface : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    (faces : List (List V))
    (hvalid : ∀ c ∈ faces, validFaceCycleBool facePair c = true)
    (hadj : ∀ c ∈ faces, ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd)
    (hcover : ∀ d : G.Dart, ∃ c ∈ faces, d.toProd ∈ cyclePairs c)
    (hsum : (faces.map List.length).sum = Fintype.card G.Dart)
    (hiso : isoCount G = 0) (hcomp : graphCompCount G = 1)
    {k F E Vn g : ℕ} (hlen : ∀ c ∈ faces, c.length = k)
    (hF : faces.length = F) (hE : G.edgeFinset.card = E) (hV : Fintype.card V = Vn)
    (hg : (E + 2 * 1 - (Vn + F)) / 2 = g) :
    eulerGenus R = g ∧ faceCount R = F ∧ ∀ O ∈ dartFaceSet R, O.card = k := by
  have hcov := faceSet_of_cycle_cover R facePair hface faces hvalid hadj hcover hsum
  have hfc : faceCount R = F := by
    unfold faceCount; rw [hcov.left, hiso, hF]; omega
  refine ⟨?_, hfc, fun O hO => ?_⟩
  · unfold eulerGenus; rw [hE, hcomp, hfc, hV]; exact hg
  · obtain ⟨c, hc, -, hclen⟩ := hcov.right.left O hO
    exact hclen.trans (hlen c hc)

/-- Nonplanarity (`g ≠ 0`) of the Kuratowski graphs `K_5` and `K_{3, 3}` (Kuratowski 1930; here
proved directly via Euler bounds rather than the full subdivision theorem) and exact minimal
toroidal genus (`g = 1`) of `K_5` (`5` quadrilateral faces), `K_{3, 3}` (`3` hexagonal faces), and
`K_7` (`21` edges, `14` triangular faces; Heffter 1891). -/
theorem nonplanarity_and_exact_toroidal_genus_k5_k33_k7 :
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 5)) ∧
    ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 7)) ∧
    eulerGenus k5ToroidalRot = 1 ∧ faceCount k5ToroidalRot = 5 ∧
    (∀ O ∈ dartFaceSet k5ToroidalRot, O.card = 4) ∧
    eulerGenus k33ToroidalRot = 1 ∧ faceCount k33ToroidalRot = 3 ∧
    (∀ O ∈ dartFaceSet k33ToroidalRot, O.card = 6) ∧
    eulerGenus k7ToroidalRot = 1 ∧ (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 ∧
    faceCount k7ToroidalRot = 14 ∧ (∀ O ∈ dartFaceSet k7ToroidalRot, O.card = 3) := by
  have hE5 : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hE33 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset.card = 9 := by decide
  have hE7 : (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 := by decide
  have hV6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hnot_top : ∀ {n : ℕ}, 3 ≤ n → 3 * n - 6 < (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      ¬ IsCombPlanar (⊤ : SimpleGraph (Fin n)) := by
    rintro n hn hgt ⟨R, hR⟩
    have hbd := ((planar_and_genus_edge_and_degree_bounds
      (⊤ : SimpleGraph (Fin n))).left R hR (by rw [Fintype.card_fin]; exact hn)).left
    rw [Fintype.card_fin] at hbd; omega
  have hnot5 : ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 5)) := hnot_top (by decide) (by omega)
  have hnot7 : ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 7)) := hnot_top (by decide) (by omega)
  have htri33 : (completeBipartiteGraph (Fin 3) (Fin 3)).CliqueFree 3 := by
    intro s hs
    obtain ⟨hcl, hsc⟩ := hs
    have hle : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (x.isLeft ≠ y.isLeft) := by
      intro x hx y hy hxy
      have hadj := hcl hx hy hxy
      cases x <;> cases y <;> simp_all [completeBipartiteGraph]
    have hcard_le2 : s.card ≤ 2 := by
      have hinj : Set.InjOn Sum.isLeft (s : Set (Fin 3 ⊕ Fin 3)) :=
        fun x hx y hy h => by_contra fun hne => hle x hx y hy hne h
      have h1 := Finset.card_image_of_injOn hinj
      have h2 : (s.image Sum.isLeft).card ≤ Fintype.card Bool := Finset.card_le_univ _
      rw [h1, Fintype.card_bool] at h2; exact h2
    omega
  have hnot33 : ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
    intro hP
    have hbd := (planar_and_genus_edge_and_degree_bounds
      (completeBipartiteGraph (Fin 3) (Fin 3))).right.left hP (by decide) htri33
    rw [hE33, hV6] at hbd; omega
  have htop_tor : ∀ {n : ℕ} (k F : ℕ) {E : ℕ}
      (R : GraphRotationSystem (⊤ : SimpleGraph (Fin n)))
      (c : Fin n) (faces : List (List (Fin n))),
      (∀ d : (⊤ : SimpleGraph (Fin n)).Dart,
        (d.snd, d.snd + c * (d.fst - d.snd)) = (faceNext R d).toProd) →
      (∀ f ∈ faces, validFaceCycleBool (fun p => (p.snd, p.snd + c * (p.fst - p.snd))) f = true) →
      (∀ f ∈ faces, ∀ p ∈ cyclePairs f, (⊤ : SimpleGraph (Fin n)).Adj p.fst p.snd) →
      (∀ d : (⊤ : SimpleGraph (Fin n)).Dart, ∃ f ∈ faces, d.toProd ∈ cyclePairs f) →
      (faces.map List.length).sum = Fintype.card (⊤ : SimpleGraph (Fin n)).Dart →
      isoCount (⊤ : SimpleGraph (Fin n)) = 0 →
      graphCompCount (⊤ : SimpleGraph (Fin n)) = 1 →
      (∀ f ∈ faces, f.length = k) → faces.length = F →
      (⊤ : SimpleGraph (Fin n)).edgeFinset.card = E → (E + 2 * 1 - (n + F)) / 2 = 1 →
      eulerGenus R = 1 ∧ faceCount R = F ∧ ∀ O ∈ dartFaceSet R, O.card = k :=
    fun {n} _ _ _ R c faces hf hv ha hc hs hi hco hlen hF hE hg =>
      uniform_faces_of_cycle_cover R (fun p => (p.snd, p.snd + c * (p.fst - p.snd))) hf faces
        hv ha hc hs hi hco hlen hF hE (Fintype.card_fin n) hg
  obtain ⟨hk5_g, hk5_F, hk5_len⟩ := htop_tor 4 5 k5ToroidalRot 2 k5Faces (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hE5 rfl
  obtain ⟨hk33_g, hk33_F, hk33_len⟩ := uniform_faces_of_cycle_cover k33ToroidalRot
    (fun p => match p.snd, p.fst with
      | Sum.inl i, Sum.inr j => (Sum.inl i, Sum.inr (j + 1))
      | Sum.inr j, Sum.inl i => (Sum.inr j, Sum.inl (i + 1))
      | a, b => (a, b))
    (fun d => by rcases d with ⟨⟨a, b⟩, hab⟩; cases a <;> cases b <;> rfl) k33Faces
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 6) (F := 3) (g := 1) (by decide) rfl hE33 hV6 rfl
  obtain ⟨hk7_g, hk7_F, hk7_len⟩ := htop_tor 3 14 k7ToroidalRot 3 k7Faces (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hE7 rfl
  exact ⟨hnot5, hnot33, hnot7, hk5_g, hk5_F, hk5_len, hk33_g, hk33_F, hk33_len,
    hk7_g, hE7, hk7_F, hk7_len⟩

end ToroidalK5K33K7

/-! #### Complete classification (`iff`) and realizations of the five Platonic spherical maps -/

section PlatonicMaps

/-- Predicate that `(G, R)` is a Schläfli-type `{p, q}` Platonic spherical map: a connected
`q`-regular simple planar rotation system whose dart-face boundaries all have length `p`. -/
@[expose] def IsPlatonicSphericalMap {V : Type u} [Fintype V] [DecidableEq V]
    (p q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G) : Prop :=
  G.Connected ∧ eulerGenus R = 0 ∧ (∀ v : V, G.degree v = q) ∧
    ∀ O ∈ dartFaceSet R, O.card = p

private def graphOfTable {n : ℕ} (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u) : SimpleGraph (Fin n) where
  Adj u v := v ∈ tbl u
  symm := ⟨hsym⟩
  loopless := ⟨hirr⟩

private instance instDecidableRelGraphOfTable {n : ℕ} (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u) :
    DecidableRel (graphOfTable tbl hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ tbl u))

private def tetTbl : Fin 4 → List (Fin 4)
  | 0 => [1, 2, 3]
  | 1 => [0, 3, 2]
  | 2 => [0, 1, 3]
  | 3 => [0, 2, 1]

private def octaTbl : Fin 6 → List (Fin 6)
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 4, 5, 2]
  | 2 => [0, 1, 5, 3]
  | 3 => [0, 2, 5, 4]
  | 4 => [0, 3, 5, 1]
  | 5 => [1, 4, 3, 2]

private def cubeTbl : Fin 8 → List (Fin 8)
  | 0 => [1, 3, 4]
  | 1 => [2, 0, 5]
  | 2 => [3, 1, 6]
  | 3 => [0, 2, 7]
  | 4 => [0, 7, 5]
  | 5 => [1, 4, 6]
  | 6 => [2, 5, 7]
  | 7 => [3, 6, 4]

private def icosaTbl : Fin 12 → List (Fin 12)
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 10, 6, 2]
  | 2 => [0, 1, 6, 7, 3]
  | 3 => [0, 2, 7, 8, 4]
  | 4 => [0, 3, 8, 9, 5]
  | 5 => [0, 4, 9, 10, 1]
  | 6 => [1, 10, 11, 7, 2]
  | 7 => [2, 6, 11, 8, 3]
  | 8 => [3, 7, 11, 9, 4]
  | 9 => [4, 8, 11, 10, 5]
  | 10 => [5, 9, 11, 6, 1]
  | 11 => [6, 10, 9, 8, 7]

private def dodecTbl (u : Fin 20) : List (Fin 20) :=
  match u.val with
  | 0 => [1, 5, 4]
  | 1 => [2, 6, 0]
  | 2 => [3, 7, 1]
  | 3 => [4, 8, 2]
  | 4 => [0, 9, 3]
  | 5 => [0, 10, 14]
  | 6 => [1, 11, 10]
  | 7 => [2, 12, 11]
  | 8 => [3, 13, 12]
  | 9 => [4, 14, 13]
  | 10 => [5, 6, 15]
  | 11 => [6, 7, 16]
  | 12 => [7, 8, 17]
  | 13 => [8, 9, 18]
  | 14 => [9, 5, 19]
  | 15 => [10, 16, 19]
  | 16 => [11, 17, 15]
  | 17 => [12, 18, 16]
  | 18 => [13, 19, 17]
  | _ => [14, 15, 18]

private def tetFaces : List (List (Fin 4)) :=
  [[0, 1, 3], [0, 2, 1], [0, 3, 2], [1, 2, 3]]

private def octaFaces : List (List (Fin 6)) :=
  [[0, 1, 4], [0, 2, 1], [0, 3, 2], [0, 4, 3], [1, 5, 4], [1, 2, 5], [2, 3, 5], [3, 4, 5]]

private def cubeFaces : List (List (Fin 8)) :=
  [[0, 1, 5, 4], [0, 3, 2, 1], [0, 4, 7, 3], [1, 2, 6, 5], [2, 3, 7, 6], [4, 5, 6, 7]]

private def icosaFaces : List (List (Fin 12)) :=
  [[0, 1, 5], [0, 2, 1], [0, 3, 2], [0, 4, 3], [0, 5, 4], [1, 10, 5], [1, 6, 10], [1, 2, 6],
   [2, 7, 6], [2, 3, 7], [3, 8, 7], [3, 4, 8], [4, 9, 8], [4, 5, 9], [5, 10, 9], [6, 11, 10],
   [6, 7, 11], [7, 8, 11], [8, 9, 11], [9, 10, 11]]

private def dodecFaces : List (List (Fin 20)) :=
  [[0, 1, 2, 3, 4], [0, 5, 10, 6, 1], [0, 4, 9, 14, 5], [1, 6, 11, 7, 2], [2, 7, 12, 8, 3],
   [3, 8, 13, 9, 4], [5, 14, 19, 15, 10], [6, 10, 15, 16, 11], [7, 11, 16, 17, 12],
   [8, 12, 17, 18, 13], [9, 13, 18, 19, 14], [15, 19, 18, 17, 16]]

private lemma connected_of_parent_tree {n : ℕ} (hn_pos : 0 < n)
    (G : SimpleGraph (Fin n)) (par : Fin n → Fin n) (dist : Fin n → ℕ)
    (hpar : ∀ u : Fin n, u = ⟨0, hn_pos⟩ ∨ (G.Adj u (par u) ∧ dist (par u) < dist u)) :
    G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hreach0 : ∀ d : ℕ, ∀ u : Fin n, dist u ≤ d → G.Reachable u ⟨0, hn_pos⟩ := by
    intro d
    induction d with
    | zero =>
      intro u hu
      rcases hpar u with rfl | ⟨_, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · omega
    | succ d ih =>
      intro u hu
      rcases hpar u with rfl | ⟨hadj, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable.trans (ih (par u) (by omega))
  exact ⟨fun u v => (hreach0 (dist u) u le_rfl).trans (hreach0 (dist v) v le_rfl).symm⟩

/-- Flat `Bool` verifier for a cyclic adjacency table and face-cycle cover of uniform face length
`p`. Avoids deep `Decidable` instance trees during kernel `decide`. -/
private def checkTableFacesBool {n : ℕ} (p : ℕ) (tbl : Fin n → List (Fin n))
    (faces : List (List (Fin n))) : Bool :=
  let facePair : Fin n × Fin n → Fin n × Fin n :=
    fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)
  faces.all (fun c =>
    validFaceCycleBool facePair c &&
    decide (c.length = p) &&
    (cyclePairs c).all (fun pr => (tbl pr.fst).any fun x => decide (x = pr.snd))) &&
  (List.finRange n).all (fun u =>
    (tbl u).all (fun v => faces.any (fun c =>
      (cyclePairs c).any fun pr => decide (pr = (u, v)))))

private lemma platonic_witness_of_table {n p q E F : ℕ} (hn_pos : 0 < n)
    (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u)
    (hnodup : ∀ u : Fin n, (tbl u).Nodup)
    (hlen : ∀ u : Fin n, (tbl u).length = q)
    (hq_pos : 1 ≤ q)
    (hnxt : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) v ∈ tbl u)
    (hprv : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) v ∈ tbl u)
    (hleft : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v)
    (hright : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v)
    (horb : ∀ u v w : Fin n, v ∈ tbl u → w ∈ tbl u →
      ∃ k < q, (listCyclicNext (tbl u))^[k] v = w)
    (faces : List (List (Fin n)))
    (hchk : checkTableFacesBool p tbl faces = true)
    (hF : faces.length = F)
    (par : Fin n → Fin n) (dist : Fin n → ℕ)
    (hpar : ∀ u : Fin n, u = ⟨0, hn_pos⟩ ∨ (par u ∈ tbl u ∧ dist (par u) < dist u))
    (h2E : n * q = 2 * E)
    (hpF : p * F = 2 * E)
    (heul : n + F = E + 2) :
    ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance p q G inst R := by
  simp only [checkTableFacesBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hchk
  have hvalid : ∀ c ∈ faces,
      validFaceCycleBool (fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)) c = true :=
    fun c hc => ((hchk.left c hc).left).left
  have hflens : ∀ c ∈ faces, c.length = p := fun c hc => ((hchk.left c hc).left).right
  have hadj : ∀ c ∈ faces, ∀ pr ∈ cyclePairs c, pr.snd ∈ tbl pr.fst := by
    intro c hc pr hpr
    obtain ⟨x, hx, rfl⟩ := (hchk.left c hc).right pr hpr
    exact hx
  have hcover : ∀ u : Fin n, ∀ v ∈ tbl u, ∃ c ∈ faces, (u, v) ∈ cyclePairs c := by
    intro u v hv
    obtain ⟨c, hc, pr, hpr, rfl⟩ := hchk.right u (List.mem_finRange u) v hv
    exact ⟨c, hc, hpr⟩
  let G := graphOfTable tbl hsym hirr
  let R := rotOfNext_aux (G := G) q
    (fun u v => listCyclicNext (tbl u) v)
    (fun u v => listCyclicPrev (tbl u) v)
    hnxt hprv hleft hright horb
  have hconnG : G.Connected := connected_of_parent_tree hn_pos G par dist hpar
  have hdeg : ∀ u : Fin n, G.degree u = q := fun u => by
    rw [degree_eq_card_filter_adj]
    change (Finset.univ.filter fun w : Fin n => w ∈ tbl u).card = q
    have hf : (Finset.univ.filter fun w : Fin n => w ∈ tbl u) = (tbl u).toFinset := by
      ext w; simp
    rw [hf, List.toFinset_card_of_nodup (hnodup u), hlen u]
  have hcardD : Fintype.card (G.Dart) = 2 * E := by
    rw [SimpleGraph.dart_card_eq_sum_degrees]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2E]
  have hE : G.edgeFinset.card = E := by
    have h2E := G.dart_card_eq_sum_degrees.trans G.sum_degrees_eq_twice_card_edges
    omega
  have hsum_faces : (faces.map List.length).sum = Fintype.card (G.Dart) := by
    have hmap : faces.map List.length = List.replicate F p := by
      rw [List.eq_replicate_iff]
      exact ⟨by simp [hF], fun k hk => by
        rcases List.mem_map.mp hk with ⟨c, hc, rfl⟩; exact hflens c hc⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm, hpF, hcardD]
  have hcov := faceSet_of_cycle_cover R
    (fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)) (fun _ => rfl) faces
    hvalid hadj (fun d => hcover d.fst d.snd d.adj) hsum_faces
  have hiso : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun u => by
    have hne : (tbl u).length ≠ 0 := by rw [hlen u]; omega
    cases ht : tbl u with
    | nil => simp [ht] at hne
    | cons w _ => exact ⟨w, by change w ∈ tbl u; rw [ht]; exact List.mem_cons_self⟩
  have hF_eq : faceCount R = F := by
    unfold faceCount; rw [hcov.left, hF, hiso, add_zero]
  have hcomp1 : graphCompCount G = 1 :=
    (rotationSystem_basic_and_bridge_laws G).right.left.mpr hconnG
  refine ⟨G, inferInstance, R, hconnG, ?_, hdeg, fun O hO => ?_⟩
  · unfold eulerGenus
    rw [hE, hcomp1, hF_eq, Fintype.card_fin]
    omega
  · obtain ⟨c, hc, -, hclen⟩ := hcov.right.left O hO
    exact hclen.trans (hflens c hc)

private lemma platonic_params_unique.{v} {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hmap : IsPlatonicSphericalMap p q G R) :
    (p = 3 ∧ q = 3 ∧ Fintype.card V = 4 ∧ G.edgeFinset.card = 6 ∧ faceCount R = 4) ∨
    (p = 3 ∧ q = 4 ∧ Fintype.card V = 6 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 8) ∨
    (p = 4 ∧ q = 3 ∧ Fintype.card V = 8 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 6) ∨
    (p = 3 ∧ q = 5 ∧ Fintype.card V = 12 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 20) ∨
    (p = 5 ∧ q = 3 ∧ Fintype.card V = 20 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 12) := by
  obtain ⟨hconn, hplan, hreg, hface⟩ := hmap
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hqV : q * Fintype.card V = 2 * G.edgeFinset.card := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_pos_degree G fun v => by rw [hreg v]; omega
  have hF_eq : faceCount R = (dartFaceSet R).card :=
    (hbasic.right.right.right R).right hiso0
  have hpF : p * faceCount R = 2 * G.edgeFinset.card := by
    have hsumF := (hbasic.right.right.right R).left
    rw [hF_eq, ← hsumF]
    calc p * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, p := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ O ∈ dartFaceSet R, O.card := Finset.sum_congr rfl fun O hO => (hface O hO).symm
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  rw [hplan, hcomp1, mul_zero, add_zero] at heuler
  set nV := Fintype.card V
  set nE := G.edgeFinset.card
  set nF := faceCount R
  have hE_pos : 1 ≤ nE := by nlinarith
  have hkey : p * q * (nV + nF) = 2 * nE * (p + q) := by
    calc p * q * (nV + nF)
        = p * (q * nV) + q * (p * nF) := by ring
      _ = p * (2 * nE) + q * (2 * nE) := by rw [hqV, hpF]
      _ = 2 * nE * (p + q) := by ring
  have hkey2 : p * q * (nE + 2) = 2 * nE * (p + q) := by
    rw [← heuler]; exact hkey
  have hp2 : p = (p - 2) + 2 := by omega
  have hq2 : q = (q - 2) + 2 := by omega
  have hprod_lt : (p - 2) * (q - 2) < 4 := by
    set a := p - 2; set b := q - 2
    rw [hp2, hq2] at hkey2
    nlinarith
  have hp_le5 : p ≤ 5 := by nlinarith
  have hq_le5 : q ≤ 5 := by nlinarith
  rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl <;>
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl
  · left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right; right; right; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right; right; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · omega
  · omega
  · right; right; right; right; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · omega
  · omega

/-- Complete classification (`iff`) and explicit realizations of all five Platonic regular
spherical maps (`{3, 3}` tetrahedron, `{3, 4}` octahedron, `{4, 3}` cube, `{3, 5}` icosahedron,
and `{5, 3}` dodecahedron). -/
theorem platonic_spherical_maps_classification_iff (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ((∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
        (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
        @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance p q G inst R) ↔
      (p, q) ∈ ([(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)] : List (ℕ × ℕ))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G),
      IsPlatonicSphericalMap p q G R →
        ((p = 3 ∧ q = 3 ∧ Fintype.card V = 4 ∧ G.edgeFinset.card = 6 ∧ faceCount R = 4) ∨
         (p = 3 ∧ q = 4 ∧ Fintype.card V = 6 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 8) ∨
         (p = 4 ∧ q = 3 ∧ Fintype.card V = 8 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 6) ∨
         (p = 3 ∧ q = 5 ∧ Fintype.card V = 12 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 20) ∨
         (p = 5 ∧ q = 3 ∧ Fintype.card V = 20 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 12))) := by
  refine ⟨⟨?_, ?_⟩, fun G _ R hmap => platonic_params_unique hp hq G R hmap⟩
  · rintro ⟨n, G, inst, R, hmap⟩
    have hres :=
      @platonic_params_unique.{0} p q hp hq (Fin n) inferInstance inferInstance G inst R hmap
    rcases hres with
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      decide
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨4, platonic_witness_of_table (p := 3) (q := 3) (E := 6) (F := 4) (by decide) tetTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) tetFaces
        (by decide) (by decide)
        (fun _ => 0) (fun u => if u.val = 0 then 0 else 1) (by decide)
        (by decide) (by decide) (by decide)⟩
    · exact ⟨6, platonic_witness_of_table (p := 3) (q := 4) (E := 12) (F := 8) (by decide) octaTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) octaFaces
        (by decide) (by decide)
        (fun u => if u.val = 5 then 1 else 0)
        (fun u => if u.val = 0 then 0 else if u.val = 5 then 2 else 1) (by decide)
        (by decide) (by decide) (by decide)⟩
    · exact ⟨8, platonic_witness_of_table (p := 4) (q := 3) (E := 12) (F := 6) (by decide) cubeTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) cubeFaces
        (by decide) (by decide)
        (fun u => match u.val with | 2 => 1 | 5 => 1 | 6 => 2 | 7 => 3 | _ => 0)
        (fun u => match u.val with | 0 => 0 | 1 | 3 | 4 => 1 | 2 | 5 | 7 => 2 | _ => 3)
        (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨12, platonic_witness_of_table (p := 3) (q := 5) (E := 30) (F := 20) (by decide)
        icosaTbl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) icosaFaces
        (by decide) (by decide)
        (fun u => match u.val with
          | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 1 | 11 => 10 | _ => 0)
        (fun u => if u.val = 0 then 0 else if u.val ≤ 5 then 1 else if u.val ≤ 10 then 2 else 3)
        (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨20, platonic_witness_of_table (p := 5) (q := 3) (E := 30) (F := 12) (by decide)
        dodecTbl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) dodecFaces
        (by decide) (by decide)
        (fun u => match u.val with
          | 2 => 1 | 3 => 4 | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 5 | 11 => 6 | 12 => 7
          | 13 => 9 | 14 => 5 | 15 => 10 | 16 => 11 | 17 => 12 | 18 => 19 | 19 => 14 | _ => 0)
        (fun u => match u.val with
          | 0 => 0 | 1 | 4 | 5 => 1 | 2 | 3 | 6 | 9 | 10 | 14 => 2
          | 7 | 8 | 11 | 13 | 15 | 19 => 3 | 12 | 16 | 18 => 4 | _ => 5)
        (by decide) (by decide) (by decide) (by decide)⟩

end PlatonicMaps

/-! ### 3. P. J. Heawood's (1890) coloring theorems & E. J. Grinberg's (1968) theorem -/

section SubgraphAndVertexDeletion

private lemma exists_rot_of_le {V : Type u} [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
      (R : GraphRotationSystem G) (hle : H ≤ G),
      G.edgeFinset.card - H.edgeFinset.card = k →
      ∃ R_H : GraphRotationSystem H,
        eulerGenus R_H ≤ eulerGenus R ∧
        ∀ d : H.Dart,
          ∃ m : ℕ, 0 < m ∧
            (R.rot^[m] ⟨d.toProd, hle d.adj⟩).toProd = (R_H.rot d).toProd ∧
            ∀ j : ℕ, 0 < j → j < m →
              ¬ H.Adj (R.rot^[j] ⟨d.toProd, hle d.adj⟩).fst
                (R.rot^[j] ⟨d.toProd, hle d.adj⟩).snd := by
  intro k
  induction k with
  | zero =>
    intro G H instG instH R hle hk0
    have hE_le : H.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    have hE_eq : H.edgeFinset.card = G.edgeFinset.card := by omega
    have hHG : H = G := by
      have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
      have hfeq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact SimpleGraph.edgeFinset_inj.mp hfeq
    subst hHG
    have hinst : instH = instG := Subsingleton.elim _ _
    subst hinst
    exact ⟨R, le_rfl, fun d => ⟨1, Nat.zero_lt_one, rfl, fun j hj1 hjlt => by omega⟩⟩
  | succ k ih =>
    intro G H _ _ R hle hk
    have hE_lt : H.edgeFinset.card < G.edgeFinset.card := by omega
    have hex_edge : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
      by_contra hnone
      push Not at hnone
      have hge : G ≤ H := fun u v huv => hnone u v huv
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hge)
      omega
    obtain ⟨u, v, huv, hnotH⟩ := hex_edge
    let G' := (G.deleteEdges {s(u, v)})
    let R' := deleteEdgeRot R huv
    have hle' : H ≤ G' := fun x y hxy =>
      deleteEdge_adj_iff.mpr ⟨hle hxy, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnotH hxy
        · exact hnotH hxy.symm⟩
    have hedge' : G'.edgeFinset.card + 1 = G.edgeFinset.card := graphEdgeCount_delEdgeGraph huv
    have hg_le' : eulerGenus R' ≤ eulerGenus R :=
      ((euler_poincare_and_deleteEdge_laws R).right.right.right.left huv).right.left
    obtain ⟨R_H, hg_H, hord'⟩ :=
      ih R' hle' (show G'.edgeFinset.card - H.edgeFinset.card = k by omega)
    refine ⟨R_H, hg_H.trans hg_le', fun d => ?_⟩
    obtain ⟨m', hm'_pos, hm'_eq, hm'_min⟩ := hord' d
    -- Each step of `R'.rot` advances along `R.rot` by 1 or 2 steps (skipping `{duv, dvu}` ∉ H).
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    have hstep_R' : ∀ z : G'.Dart,
        ∃ t : ℕ, 0 < t ∧
          (R.rot^[t] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).toProd = (R'.rot z).toProd ∧
          ∀ j : ℕ, 0 < j → j < t →
            ¬ H.Adj (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).fst
              (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).snd := by
      intro z
      have hz_adj := deleteEdge_adj_iff.mp z.adj
      let zg : G.Dart := ⟨z.toProd, hz_adj.left⟩
      have hne_u : zg ≠ duv := fun h => hz_adj.right (Or.inl
        ⟨congrArg (fun t : G.Dart => t.fst) h,
         congrArg (fun t : G.Dart => t.snd) h⟩)
      have hne_v : zg ≠ dvu := fun h => hz_adj.right (Or.inr
        ⟨congrArg (fun t : G.Dart => t.fst) h,
         congrArg (fun t : G.Dart => t.snd) h⟩)
      have hne_d : duv ≠ dvu := fun h =>
        G.ne_of_adj huv (congrArg (fun t : G.Dart => t.fst) h)
      have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
        G.ne_of_adj huv
          ((R.rot_fst dvu).symm.trans (congrArg (fun t : G.Dart => t.fst) h)).symm
      have hrot_duv_ne_dvu : R.rot duv ≠ dvu := fun h =>
        G.ne_of_adj huv
          ((R.rot_fst duv).symm.trans (congrArg (fun t : G.Dart => t.fst) h))
      have hR'_val : (R'.rot z).toProd =
          (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩ ⟨zg, hne_u⟩).val.toProd :=
        rfl
      have hsub_ne : (⟨zg, hne_u⟩ : {w : G.Dart // w ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
        fun h => hne_v (congrArg Subtype.val h)
      rw [splicePerm_apply_of_ne (spliceRestrict R.rot duv) hsub_ne] at hR'_val
      by_cases hit_u : R.rot zg = duv
      · have hrot1_val : (spliceRestrict R.rot duv ⟨zg, hne_u⟩).val = R.rot duv := by
          change splicePerm R.rot duv zg = R.rot duv
          rw [splicePerm_apply_of_ne R.rot hne_u, ite_eq_left hit_u]
        have hnot_v : spliceRestrict R.rot duv ⟨zg, hne_u⟩ ≠ ⟨dvu, hne_d.symm⟩ := fun h =>
          hrot_duv_ne_dvu (hrot1_val.symm.trans (congrArg Subtype.val h))
        rw [ite_eq_right hnot_v, hrot1_val] at hR'_val
        refine ⟨2, by decide, ?_, fun j hj1 hj2 => ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_one, hit_u, hR'_val]
        · have hj_eq : j = 1 := by omega
          subst hj_eq
          rw [Function.iterate_one, hit_u]
          exact hnotH
      · have hrot1_val : (spliceRestrict R.rot duv ⟨zg, hne_u⟩).val = R.rot zg := by
          change splicePerm R.rot duv zg = R.rot zg
          rw [splicePerm_apply_of_ne R.rot hne_u, ite_eq_right hit_u]
        by_cases hit_v : R.rot zg = dvu
        · have hsub_eq : spliceRestrict R.rot duv ⟨zg, hne_u⟩ = ⟨dvu, hne_d.symm⟩ :=
            Subtype.ext (hrot1_val.trans hit_v)
          rw [ite_eq_left hsub_eq] at hR'_val
          have hρ₁_dvu : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
            change splicePerm R.rot duv dvu = R.rot dvu
            rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu_ne_duv]
          rw [hρ₁_dvu] at hR'_val
          refine ⟨2, by decide, ?_, fun j hj1 hj2 => ?_⟩
          · rw [Function.iterate_succ_apply', Function.iterate_one, hit_v, hR'_val]
          · have hj_eq : j = 1 := by omega
            subst hj_eq
            rw [Function.iterate_one, hit_v]
            exact fun h => hnotH h.symm
        · have hnot_v : spliceRestrict R.rot duv ⟨zg, hne_u⟩ ≠ ⟨dvu, hne_d.symm⟩ := fun h =>
            hit_v (hrot1_val.symm.trans (congrArg Subtype.val h))
          rw [ite_eq_right hnot_v, hrot1_val] at hR'_val
          exact ⟨1, Nat.zero_lt_one, by rw [Function.iterate_one, hR'_val], fun j h1 h2 => by omega⟩
    -- Lift `m'` steps of `R'.rot` to steps of `R.rot`
    have hlift_iter : ∀ n : ℕ, n ≤ m' → ∀ z : G'.Dart,
        (∀ r : ℕ, 0 < r → r < n →
          ¬ H.Adj (R'.rot^[r] z).fst (R'.rot^[r] z).snd) →
        ∃ t : ℕ, (n = 0 → t = 0) ∧ (0 < n → 0 < t) ∧
          (R.rot^[t] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).toProd =
            (R'.rot^[n] z).toProd ∧
          ∀ j : ℕ, 0 < j → j < t →
            ¬ H.Adj (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).fst
              (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).snd := by
      intro n
      induction n with
      | zero =>
        intro _ z _
        exact ⟨0, fun _ => rfl, fun h => by omega, rfl, fun j h1 h2 => by omega⟩
      | succ r ihr =>
        intro hr z hmid
        obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_min⟩ := hstep_R' z
        have hmid' : ∀ s : ℕ, 0 < s → s < r →
            ¬ H.Adj (R'.rot^[s] (R'.rot z)).fst (R'.rot^[s] (R'.rot z)).snd := by
          intro s hs1 hsr
          have h1 : R'.rot^[s] (R'.rot z) = R'.rot^[s + 1] z :=
            (Function.iterate_succ_apply R'.rot s z).symm
          rw [h1]
          exact hmid (s + 1) (by omega) (by omega)
        obtain ⟨t₂, ht₂_zero, ht₂_pos, ht₂_eq, ht₂_min⟩ := ihr (by omega) (R'.rot z) hmid'
        refine ⟨t₂ + t₁, fun h => by omega, fun _ => by omega, ?_, fun j hj1 hjlt => ?_⟩
        · have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
              ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
            SimpleGraph.Dart.ext _ _ ht₁_eq
          rw [Function.iterate_add_apply, heq_dart, ht₂_eq, Function.iterate_succ_apply]
        · by_cases hlt1 : j < t₁
          · exact ht₁_min j hj1 hlt1
          · by_cases heq1 : j = t₁
            · have hnot0 : r ≠ 0 := fun hr0 => by have := ht₂_zero hr0; omega
              have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
                SimpleGraph.Dart.ext _ _ ht₁_eq
              rw [heq1, heq_dart]
              have h1 := hmid 1 (by decide) (by omega)
              rwa [Function.iterate_one] at h1
            · have hjt : 0 < j - t₁ ∧ j - t₁ < t₂ := by omega
              have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
                SimpleGraph.Dart.ext _ _ ht₁_eq
              have hsplit : R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  R.rot^[j - t₁] ⟨(R'.rot z).toProd,
                    (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ := by
                rw [← heq_dart, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
              rw [hsplit]
              exact ht₂_min (j - t₁) hjt.left hjt.right
    obtain ⟨t, -, ht_pos, ht_eq, ht_min⟩ := hlift_iter m' le_rfl ⟨d.toProd, hle' d.adj⟩ hm'_min
    exact ⟨t, ht_pos hm'_pos, ht_eq.trans hm'_eq, ht_min⟩

/-- Deleting a vertex `v` from `(G, R)` yields a rotation system on `G.induce {x : V | x ≠ v}`
of Euler genus at most `eulerGenus R`. -/
private lemma exists_rot_delete_vertex {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) (v : V) :
    ∃ R_v : GraphRotationSystem (G.induce ((Finset.univ.erase v : Finset V) : Set V)),
      eulerGenus R_v ≤ eulerGenus R := by
  let G_iso : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
      symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.right, h.right.left⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.left⟩ }
  have : DecidableRel G_iso.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have hle : G_iso ≤ G := fun _ _ h => h.left
  obtain ⟨R_iso, hg_iso, -⟩ :=
    exists_rot_of_le (G.edgeFinset.card - G_iso.edgeFinset.card) R hle rfl
  let S : Finset V := Finset.univ.erase v
  have hclosed : ∀ x y : V, G_iso.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => by
    simp [S, h.right.left, h.right.right]
  have hsp := split_closed_subset R_iso S hclosed
  let R₁ := restrictClosedRot R_iso S hclosed
  have hg₁ : eulerGenus R₁ ≤ eulerGenus R_iso := by
    have h := hsp.right.right.right.right
    change eulerGenus R_iso = eulerGenus R₁ + _ at h
    omega
  have hG_eq : G_iso.induce (S : Set V) = G.induce (S : Set V) := by
    ext x y
    have hx : x.val ≠ v := (Finset.mem_erase.mp x.property).left
    have hy : y.val ≠ v := (Finset.mem_erase.mp y.property).left
    simp [G_iso, hx, hy]
  let lift : (G.induce (S : Set V)).Dart ≃ (G_iso.induce (S : Set V)).Dart :=
    { toFun := fun d => ⟨d.toProd, ⟨d.adj,
        (Finset.mem_erase.mp d.fst.property).left,
        (Finset.mem_erase.mp d.snd.property).left⟩⟩
      invFun := fun d => ⟨d.toProd, d.adj.left⟩
      left_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl
      right_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl }
  let R_out : GraphRotationSystem (G.induce (S : Set V)) :=
    { rot := lift.symm.permCongr R₁.rot
      rot_fst := fun d => R₁.rot_fst (lift d)
      rot_single_orbit := fun d₁ d₂ hfst => by
        have horb := R₁.rot_single_orbit (lift d₁) (lift d₂) hfst
        have hpc := permOrbitFinset_permCongr lift.symm R₁.rot (lift d₁)
        rw [Equiv.symm_apply_apply] at hpc
        rw [hpc]
        exact Finset.mem_image.mpr ⟨lift d₂, horb, Equiv.symm_apply_apply lift d₂⟩ }
  refine ⟨R_out, ?_⟩
  have hge_eq : eulerGenus R_out = eulerGenus R₁ := by
    unfold eulerGenus faceCount graphCompCount isoCount
    have hedge : (G.induce (S : Set V)).edgeFinset.card =
        (G_iso.induce (S : Set V)).edgeFinset.card := by
      congr 1; ext e; simp [hG_eq]
    have hcomp : ((Finset.univ : Finset ↥(S : Set V)).image
          (compFinset (G.induce (S : Set V)))).card =
        ((Finset.univ : Finset ↥(S : Set V)).image
          (compFinset (G_iso.induce (S : Set V)))).card := by
      congr 2; ext u v; rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable, hG_eq]
    have hiso_eq : (Finset.univ.filter fun u : ↥(S : Set V) =>
          ∀ w : ↥(S : Set V), ¬ (G.induce (S : Set V)).Adj u w).card =
        (Finset.univ.filter fun u : ↥(S : Set V) =>
          ∀ w : ↥(S : Set V), ¬ (G_iso.induce (S : Set V)).Adj u w).card := by
      congr 1; ext u; simp [hG_eq]
    have hfn : faceNext R_out = lift.symm.permCongr (faceNext R₁) :=
      Equiv.ext fun d => SimpleGraph.Dart.ext _ _ rfl
    rw [hedge, hcomp, hiso_eq, hfn, permOrbitCount_permCongr]
  exact (le_of_eq hge_eq).trans (hg₁.trans hg_iso)

end SubgraphAndVertexDeletion

/-! #### P. J. Heawood's (1890) Planar Five-Color Theorem -/

section HeawoodFiveColor

private abbrev pathAdj {W : Type u} (xs : List W) (x y : W) : Prop :=
  ∃ i : Fin (xs.length - 1),
    (x = xs[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∧
      y = xs[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) ∨
    (x = xs[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      y = xs[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))

private abbrev spokeAdj {W : Type u} (v a0 a1 a2 a3 x y : W) : Prop :=
  (x = v ∧ (y = a0 ∨ y = a1 ∨ y = a2 ∨ y = a3)) ∨
  (y = v ∧ (x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3))

private def crossingSubgraph {W : Type u} (v a0 a1 a2 a3 : W) (ps qs : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] ≠ ps[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < qs.length), qs[j] ≠ qs[j + 1])
    (hv_ne : a0 ≠ v ∧ a1 ≠ v ∧ a2 ≠ v ∧ a3 ≠ v) : SimpleGraph W where
  Adj x y := spokeAdj v a0 a1 a2 a3 x y ∨ pathAdj ps x y ∨ pathAdj qs x y
  symm := ⟨fun _ _ h => h.elim
    (fun hs => Or.inl (hs.elim Or.inr Or.inl))
    (fun hpq => Or.inr (hpq.elim
      (fun ⟨i, hi⟩ => Or.inl ⟨i, hi.elim (fun p => Or.inr ⟨p.right, p.left⟩)
        (fun p => Or.inl ⟨p.right, p.left⟩)⟩)
      (fun ⟨i, hi⟩ => Or.inr ⟨i, hi.elim (fun p => Or.inr ⟨p.right, p.left⟩)
        (fun p => Or.inl ⟨p.right, p.left⟩)⟩)))⟩
  loopless := ⟨fun x h => by
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
    · rcases h with h | h | h | h
      · exact hv_ne.left h.symm
      · exact hv_ne.right.left h.symm
      · exact hv_ne.right.right.left h.symm
      · exact hv_ne.right.right.right h.symm
    · rcases h with h | h | h | h
      · exact hv_ne.left h.symm
      · exact hv_ne.right.left h.symm
      · exact hv_ne.right.right.left h.symm
      · exact hv_ne.right.right.right h.symm
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h1.symm.trans h2)
      · exact hp_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h2.symm.trans h1)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hq_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h1.symm.trans h2)
      · exact hq_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h2.symm.trans h1)⟩

private instance instDecidableRelCrossingSubgraph {W : Type u} [DecidableEq W]
    (v a0 a1 a2 a3 : W) (ps qs : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] ≠ ps[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < qs.length), qs[j] ≠ qs[j + 1])
    (hv_ne : a0 ≠ v ∧ a1 ≠ v ∧ a2 ≠ v ∧ a3 ≠ v) :
    DecidableRel (crossingSubgraph v a0 a1 a2 a3 ps qs hp_ne hq_ne hv_ne).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private lemma rot_eq_other_of_deg_two {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H)
    {x a b : W} (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b)
    (honly : ∀ w : W, H.Adj x w → w = a ∨ w = b) :
    R.rot ⟨(x, a), ha⟩ = ⟨(x, b), hb⟩ := by
  let da : H.Dart := ⟨(x, a), ha⟩
  let db : H.Dart := ⟨(x, b), hb⟩
  have hfst : (R.rot da).fst = x := R.rot_fst da
  have hadj : H.Adj x (R.rot da).snd := hfst ▸ (R.rot da).adj
  rcases honly (R.rot da).snd hadj with h_eq_a | h_eq_b
  · exfalso
    have hfix : R.rot da = da := SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_a)
    have horb := R.rot_single_orbit da db rfl
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot da db).mp horb
    have hfixk : ∀ n : ℕ, R.rot^[n] da = da := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hfixk k] at hk
    exact hab (congrArg (fun d : H.Dart => d.snd) hk)
  · exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_b)

private lemma faceNext_leg_mem_orbit {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H)
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v)) :
    (⟨(xs[xs.length - 1], v), hvxl.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) ⟨(v, xs[0]), hvx0⟩ ∧
    ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈
        permOrbitFinset (faceNext R) ⟨(v, xs[0]), hvx0⟩ := by
  let dstart : H.Dart := ⟨(v, xs[0]), hvx0⟩
  have hstep_idx : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) dstart := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hne : v ≠ xs[1] := fun h => hv_not (h ▸ List.getElem_mem hi)
      have hrot_x0 : R.rot ⟨(xs[0], v), hvx0.symm⟩ = ⟨(xs[0], xs[1]), hch 0 hi⟩ :=
        rot_eq_other_of_deg_two R hvx0.symm (hch 0 hi) hne fun w hw => by
          have hd := hdeg_x 0 (by omega) w hw
          simp only [↓reduceIte, dite_eq_left hi] at hd
          exact hd
      exact (mem_permOrbitFinset_iff (faceNext R) dstart _).mpr ⟨1, hrot_x0⟩
    | succ m ihm =>
      intro hi
      have hm1 : m + 1 < xs.length := by omega
      have hprev := ihm hm1
      have hne : xs[m] ≠ xs[m + 2] := fun h => by
        have := (List.Nodup.getElem_inj_iff hx_nd).mp h; omega
      have hrot_xm : R.rot ⟨(xs[m + 1], xs[m]), (hch m hm1).symm⟩ =
          ⟨(xs[m + 1], xs[m + 2]), hch (m + 1) hi⟩ :=
        rot_eq_other_of_deg_two R (hch m hm1).symm (hch (m + 1) hi) hne fun w hw => by
          have hd := hdeg_x (m + 1) hm1 w hw
          simp only [ite_eq_right (Nat.succ_ne_zero m), dite_eq_left hi, Nat.add_sub_cancel] at hd
          exact hd
      exact permOrbitFinset_trans hprev ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot_xm⟩)
  have hlast_idx : xs.length - 2 + 1 < xs.length := by omega
  have hprev_last := hstep_idx (xs.length - 2) hlast_idx
  have heq_last : xs.length - 2 + 1 = xs.length - 1 := by omega
  have hne_end : xs[xs.length - 2] ≠ v := fun h => hv_not (h ▸ List.getElem_mem (by omega))
  have hadj_last : H.Adj xs[xs.length - 1] xs[xs.length - 2] := by
    have h1 := (hch (xs.length - 2) hlast_idx).symm
    rwa [getElem_congr_idx (c := xs) heq_last] at h1
  have hrot_end : R.rot ⟨(xs[xs.length - 1], xs[xs.length - 2]), hadj_last⟩ =
      ⟨(xs[xs.length - 1], v), hvxl.symm⟩ :=
    rot_eq_other_of_deg_two R hadj_last hvxl.symm hne_end fun w hw => by
      have hd := hdeg_x (xs.length - 1) (by omega) w hw
      have hn0 : xs.length - 1 ≠ 0 := by omega
      have hnl : ¬ xs.length - 1 + 1 < xs.length := by omega
      have hsub : xs.length - 1 - 1 = xs.length - 2 := by omega
      simp only [ite_eq_right hn0, dite_eq_right hnl] at hd
      rwa [getElem_congr_idx (w := (by omega)) hsub] at hd
  have hprev_cast : (⟨(xs[xs.length - 2], xs[xs.length - 1]), hadj_last.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) dstart := by
    have hdeq : (⟨(xs[xs.length - 2], xs[xs.length - 1]), hadj_last.symm⟩ : H.Dart) =
        ⟨(xs[xs.length - 2], xs[xs.length - 2 + 1]), hch (xs.length - 2) hlast_idx⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext rfl (getElem_congr_idx (w := (by omega)) heq_last.symm))
    rwa [hdeq]
  exact ⟨permOrbitFinset_trans hprev_cast ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot_end⟩),
    hstep_idx⟩

private lemma faceNext_rev_leg_mem_orbit {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H)
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v)) :
    (⟨(xs[0], v), hvx0.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvxl⟩ ∧
    ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ : H.Dart) ∈
        permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvxl⟩ := by
  have hr_len : xs.reverse.length = xs.length := List.length_reverse
  have hr0 : xs.reverse[0]'(by omega) = xs[xs.length - 1] := by
    rw [List.getElem_reverse]; exact getElem_congr_idx (w := (by omega)) (by omega)
  have hrl : xs.reverse[xs.reverse.length - 1]'(by omega) = xs[0] := by
    rw [List.getElem_reverse]; exact getElem_congr_idx (w := (by omega)) (by omega)
  have hr_ch : ∀ (i : ℕ) (hi : i + 1 < xs.reverse.length),
      H.Adj xs.reverse[i] xs.reverse[i + 1] := by
    intro i hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : xs.length - 1 - i = (xs.length - 1 - (i + 1)) + 1 := by omega
    have hlt : xs.length - 1 - (i + 1) + 1 < xs.length := by omega
    have h1 := (hch (xs.length - 1 - (i + 1)) hlt).symm
    rwa [getElem_congr_idx (c := xs) hidx.symm] at h1
  have hr_deg : ∀ (i : ℕ) (hi : i < xs.reverse.length) (w : W), H.Adj xs.reverse[i] w →
      (w = if i = 0 then v else xs.reverse[i - 1]) ∨
      (w = if hl : i + 1 < xs.reverse.length then xs.reverse[i + 1] else v) := by
    intro i hi w hw
    rw [List.getElem_reverse] at hw
    have hd := hdeg_x (xs.length - 1 - i) (by omega) w hw
    rcases hd with h1 | h2
    · right
      by_cases hl : i + 1 < xs.reverse.length
      · have hn0 : xs.length - 1 - i ≠ 0 := by omega
        simp only [ite_eq_right hn0] at h1
        simp only [dite_eq_left hl, List.getElem_reverse]
        exact h1.trans (getElem_congr_idx (w := (by omega)) (by omega))
      · have h0 : xs.length - 1 - i = 0 := by omega
        simp only [ite_eq_left h0] at h1
        simp only [dite_eq_right hl]; exact h1
    · left
      by_cases h0 : i = 0
      · have hnl : ¬ xs.length - 1 - i + 1 < xs.length := by omega
        simp only [dite_eq_right hnl] at h2
        simp only [ite_eq_left h0]; exact h2
      · have hl : xs.length - 1 - i + 1 < xs.length := by omega
        simp only [dite_eq_left hl] at h2
        simp only [ite_eq_right h0, List.getElem_reverse]
        exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
  have hv_r0 : H.Adj v (xs.reverse[0]'(by omega)) := hr0.symm ▸ hvxl
  have hv_rl : H.Adj v (xs.reverse[xs.reverse.length - 1]'(by omega)) := hrl.symm ▸ hvx0
  have ⟨hend, hforw⟩ := faceNext_leg_mem_orbit R v xs.reverse (by omega)
    (List.nodup_reverse.mpr hx_nd) (by simpa using hv_not) hr_ch hv_r0 hv_rl hr_deg
  have hd_start_eq : (⟨(v, xs.reverse[0]'(by omega)), hv_r0⟩ : H.Dart) =
      ⟨(v, xs[xs.length - 1]), hvxl⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext rfl hr0)
  have hd_end_eq : (⟨(xs.reverse[xs.reverse.length - 1]'(by omega), v), hv_rl.symm⟩ : H.Dart) =
      ⟨(xs[0], v), hvx0.symm⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext hrl rfl)
  rw [hd_start_eq, hd_end_eq] at hend
  simp_rw [hd_start_eq] at hforw
  refine ⟨hend, fun i hi => ?_⟩
  have hj : xs.length - 2 - i + 1 < xs.reverse.length := by omega
  have hmem := hforw (xs.length - 2 - i) hj
  have heq1 : xs.reverse[xs.length - 2 - i]'(by omega) = xs[i + 1] := by
    rw [List.getElem_reverse]; exact getElem_congr_idx (w := (by omega)) (by omega)
  have heq2 : xs.reverse[xs.length - 2 - i + 1]'hj = xs[i] := by
    rw [List.getElem_reverse]; exact getElem_congr_idx (w := (by omega)) (by omega)
  have hdeq : (⟨(xs.reverse[xs.length - 2 - i]'(by omega), xs.reverse[xs.length - 2 - i + 1]'hj),
      hr_ch (xs.length - 2 - i) hj⟩ : H.Dart) = ⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext heq1 heq2)
  rwa [hdeq] at hmem

private lemma vertDeg_eq_two_of_path {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v))
    {x : W} (hx : x ∈ xs) : H.degree x = 2 := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [degree_eq_card_filter_adj]
  let a : W := if i = 0 then v else xs[i - 1]
  let b : W := if hl : i + 1 < xs.length then xs[i + 1] else v
  have ha_adj : H.Adj xs[i] a := by
    by_cases h0 : i = 0
    · subst h0; simp only [a, ↓reduceIte]; exact hvx0.symm
    · simp only [a, ite_eq_right h0]
      have hm : i - 1 + 1 < xs.length := by omega
      have h1 := (hch (i - 1) hm).symm
      rwa [getElem_congr_idx (c := xs) (by omega : i - 1 + 1 = i)] at h1
  have hb_adj : H.Adj xs[i] b := by
    by_cases hl : i + 1 < xs.length
    · simp only [b, dite_eq_left hl]; exact hch i hl
    · simp only [b, dite_eq_right hl]
      have h1 := hvxl.symm
      rwa [getElem_congr_idx (c := xs) (by omega : xs.length - 1 = i)] at h1
  have hab : a ≠ b := by
    by_cases h0 : i = 0
    · have hl : i + 1 < xs.length := by omega
      simp only [a, b, ite_eq_left h0, dite_eq_left hl]
      exact fun h => hv_not (h ▸ List.getElem_mem hl)
    · by_cases hl : i + 1 < xs.length
      · simp only [a, b, ite_eq_right h0, dite_eq_left hl]
        intro h; have := (List.Nodup.getElem_inj_iff hx_nd).mp h; omega
      · simp only [a, b, ite_eq_right h0, dite_eq_right hl]
        exact fun h => hv_not (h ▸ List.getElem_mem (by omega))
  have hset : (Finset.univ.filter fun w : W => H.Adj xs[i] w) = {a, b} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨hdeg_x i hi w, fun h => h.elim (fun he => he ▸ ha_adj) (fun he => he ▸ hb_adj)⟩
  rw [hset, Finset.card_pair hab]

private lemma path_darts_mem_orbit {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H)
    (v : W) (d0 : H.Dart) (xs : List W) (hx2 : 2 ≤ xs.length)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v))
    (hx0v : (⟨(xs[0], v), hvx0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hxlv : (⟨(xs[xs.length - 1], v), hvxl.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hfwd : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hbwd : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (d : H.Dart) (hfx : d.fst ∈ xs) : d ∈ permOrbitFinset (faceNext R) d0 := by
  obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hfx
  have hadj : H.Adj xs[i] d.snd := hfi ▸ d.adj
  rcases hdeg_x i hi d.snd hadj with hleft | hright
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hleft
      exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfi.symm hleft) :
        d = ⟨(xs[0], v), hvx0.symm⟩) ▸ hx0v
    · simp only [ite_eq_right hi0] at hleft
      have hm : i - 1 + 1 < xs.length := by omega
      have hdeq : d = ⟨(xs[i - 1 + 1], xs[i - 1]), (hch (i - 1) hm).symm⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext
          (hfi.symm.trans (getElem_congr_idx (c := xs) (by omega : i = i - 1 + 1))) hleft)
      exact hdeq ▸ hbwd (i - 1) hm
  · by_cases hil : i + 1 < xs.length
    · simp only [dite_eq_left hil] at hright
      exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfi.symm hright) :
        d = ⟨(xs[i], xs[i + 1]), hch i hil⟩) ▸ hfwd i hil
    · simp only [dite_eq_right hil] at hright
      have hdeq : d = ⟨(xs[xs.length - 1], v), hvxl.symm⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext
          (hfi.symm.trans (getElem_congr_idx (c := xs) (by omega : i = xs.length - 1))) hright)
      exact hdeq ▸ hxlv

/-- Pure combinatorial crossing-paths genus-`1` lemma: a hub `v` of degree `4` with cyclic rotation
`ps[0] → qs[0] → ps[p-1] → qs[q-1] → ps[0]` joined to two vertex-disjoint simple paths `ps` and
`qs` (each of length `≥ 2`, all internal/endpoint vertices of degree `2`) has a single face and
`eulerGenus R = 1`. -/
private lemma crossing_paths_eulerGenus_eq_one {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H)
    (v : W) (ps qs : List W)
    (hp2 : 2 ≤ ps.length) (hq2 : 2 ≤ qs.length)
    (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : v ∉ ps) (hv_not_q : v ∉ qs)
    (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hcover : ∀ w : W, w = v ∨ w ∈ ps ∨ w ∈ qs)
    (hchain_p : ∀ (i : ℕ) (hi : i + 1 < ps.length), H.Adj ps[i] ps[i + 1])
    (hchain_q : ∀ (j : ℕ) (hj : j + 1 < qs.length), H.Adj qs[j] qs[j + 1])
    (hv_p0 : H.Adj v ps[0]) (hv_plast : H.Adj v ps[ps.length - 1])
    (hv_q0 : H.Adj v qs[0]) (hv_qlast : H.Adj v qs[qs.length - 1])
    (hdeg_v : ∀ w : W, H.Adj v w →
      w = ps[0] ∨ w = ps[ps.length - 1] ∨ w = qs[0] ∨ w = qs[qs.length - 1])
    (hdeg_p : ∀ (i : ℕ) (hi : i < ps.length) (w : W), H.Adj ps[i] w →
      (w = if i = 0 then v else ps[i - 1]) ∨
      (w = if hl : i + 1 < ps.length then ps[i + 1] else v))
    (hdeg_q : ∀ (j : ℕ) (hj : j < qs.length) (w : W), H.Adj qs[j] w →
      (w = if j = 0 then v else qs[j - 1]) ∨
      (w = if hl : j + 1 < qs.length then qs[j + 1] else v))
    (hrot0 : R.rot ⟨(v, ps[0]), hv_p0⟩ = ⟨(v, qs[0]), hv_q0⟩)
    (hrot1 : R.rot ⟨(v, qs[0]), hv_q0⟩ = ⟨(v, ps[ps.length - 1]), hv_plast⟩)
    (hrot2 : R.rot ⟨(v, ps[ps.length - 1]), hv_plast⟩ = ⟨(v, qs[qs.length - 1]), hv_qlast⟩)
    (hrot3 : R.rot ⟨(v, qs[qs.length - 1]), hv_qlast⟩ = ⟨(v, ps[0]), hv_p0⟩) :
    eulerGenus R = 1 := by
  let d0 : H.Dart := ⟨(v, ps[0]), hv_p0⟩
  let d1 : H.Dart := ⟨(v, qs[0]), hv_q0⟩
  let d2 : H.Dart := ⟨(v, ps[ps.length - 1]), hv_plast⟩
  let d3 : H.Dart := ⟨(v, qs[qs.length - 1]), hv_qlast⟩
  have ⟨hleg1_end, hleg1_fwd⟩ :=
    faceNext_leg_mem_orbit R v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p
  have hd3_in : d3 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hleg1_end ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot2⟩)
  have ⟨hleg2_end, hleg2_bwd⟩ :=
    faceNext_rev_leg_mem_orbit R v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q
  have hq0v_in : (⟨(qs[0], v), hv_q0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hd3_in hleg2_end
  have hd2_in : d2 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hq0v_in ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot1⟩)
  have ⟨hleg3_end, hleg3_bwd⟩ :=
    faceNext_rev_leg_mem_orbit R v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p
  have hp0v_in : (⟨(ps[0], v), hv_p0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hd2_in hleg3_end
  have hd1_in : d1 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hp0v_in ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot0⟩)
  have ⟨hleg4_end, hleg4_fwd⟩ :=
    faceNext_leg_mem_orbit R v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q
  have hqlv_in : (⟨(qs[qs.length - 1], v), hv_qlast.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) d0 := permOrbitFinset_trans hd1_in hleg4_end
  have hall_in : ∀ d : H.Dart, d ∈ permOrbitFinset (faceNext R) d0 := by
    intro d
    rcases hcover d.fst with hfv | hfp | hfq
    · have hadj : H.Adj v d.snd := hfv ▸ d.adj
      rcases hdeg_v d.snd hadj with hs | hs | hs | hs
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d0) ▸ mem_permOrbitFinset_self _ _
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d2) ▸ hd2_in
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d1) ▸ hd1_in
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d3) ▸ hd3_in
    · exact path_darts_mem_orbit R v d0 ps hp2 hchain_p hv_p0 hv_plast hdeg_p hp0v_in hleg1_end
        hleg1_fwd (fun i hi => permOrbitFinset_trans hd2_in (hleg3_bwd i hi)) d hfp
    · exact path_darts_mem_orbit R v d0 qs hq2 hchain_q hv_q0 hv_qlast hdeg_q hq0v_in hqlv_in
        (fun j hj => permOrbitFinset_trans hd1_in (hleg4_fwd j hj))
        (fun j hj => permOrbitFinset_trans hd3_in (hleg2_bwd j hj)) d hfq
  have horb1 : permOrbitCount (faceNext R) = 1 := by
    unfold permOrbitCount
    have himg : (Finset.univ : Finset (H.Dart)).image (permOrbitFinset (faceNext R)) =
        {permOrbitFinset (faceNext R) d0} := by
      ext O
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨d, hd⟩ => hd.symm.trans (permOrbitFinset_eq_of_mem (hall_in d)),
        fun h => ⟨d0, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  have hunion : (Finset.univ : Finset W) = insert v (ps.toFinset ∪ qs.toFinset) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
      true_iff]; exact hcover w
  have hv_not_u : v ∉ ps.toFinset ∪ qs.toFinset := by simp [hv_not_p, hv_not_q]
  have hdisj_f : Disjoint ps.toFinset qs.toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hdisj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  have hV_eq : Fintype.card W = 1 + ps.length + qs.length := by
    rw [← Finset.card_univ, hunion, Finset.card_insert_of_notMem hv_not_u,
      Finset.card_union_of_disjoint hdisj_f, List.toFinset_card_of_nodup hp_nd,
      List.toFinset_card_of_nodup hq_nd]
    omega
  have hdeg_v_eq : H.degree v = 4 := by
    rw [degree_eq_card_filter_adj]
    have hset : (Finset.univ.filter fun w : W => H.Adj v w) =
        {ps[0], ps[ps.length - 1], qs[0], qs[qs.length - 1]} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hdeg_v w, fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact hv_p0
        · exact hv_plast
        · exact hv_q0
        · exact hv_qlast⟩
    have hp0_ne_pl : ps[0] ≠ ps[ps.length - 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
    have hq0_ne_ql : qs[0] ≠ qs[qs.length - 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hq_nd).mp h; omega
    have hp0_ne_q0 : ps[0] ≠ qs[0] := fun h =>
      hdisj ps[0] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hp0_ne_ql : ps[0] ≠ qs[qs.length - 1] := fun h =>
      hdisj ps[0] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hpl_ne_q0 : ps[ps.length - 1] ≠ qs[0] := fun h =>
      hdisj ps[ps.length - 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hpl_ne_ql : ps[ps.length - 1] ≠ qs[qs.length - 1] := fun h =>
      hdisj ps[ps.length - 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    rw [hset, Finset.card_insert_of_notMem (by simp [hp0_ne_pl, hp0_ne_q0, hp0_ne_ql]),
      Finset.card_insert_of_notMem (by simp [hpl_ne_q0, hpl_ne_ql]), Finset.card_pair hq0_ne_ql]
  have hdeg_p2 : ∀ x ∈ ps, H.degree x = 2 := fun _ hx =>
    vertDeg_eq_two_of_path v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p hx
  have hdeg_q2 : ∀ x ∈ qs, H.degree x = 2 := fun _ hx =>
    vertDeg_eq_two_of_path v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q hx
  have hsum_path : ∀ (xs : List W), xs.Nodup → (∀ x ∈ xs, H.degree x = 2) →
      ∑ x ∈ xs.toFinset, H.degree x = 2 * xs.length := fun xs hnd h2 => by
    calc ∑ x ∈ xs.toFinset, H.degree x = ∑ _x ∈ xs.toFinset, 2 :=
          Finset.sum_congr rfl fun x hx => h2 x (List.mem_toFinset.mp hx)
      _ = 2 * xs.length := by
          rw [Finset.sum_const, List.toFinset_card_of_nodup hnd, smul_eq_mul, mul_comm]
  have hsum_deg : ∑ w : W, H.degree w = 4 + 2 * ps.length + 2 * qs.length := by
    rw [hunion, Finset.sum_insert hv_not_u, Finset.sum_union hdisj_f, hdeg_v_eq,
      hsum_path ps hp_nd hdeg_p2, hsum_path qs hq_nd hdeg_q2]
    omega
  have hE_eq : H.edgeFinset.card = Fintype.card W + 1 := by
    have h2E := H.sum_degrees_eq_twice_card_edges
    omega
  have hiso0 : isoCount H = 0 := isoCount_eq_zero_of_pos_degree H fun w => by
    rcases hcover w with rfl | hwp | hwq
    · rw [hdeg_v_eq]; omega
    · rw [hdeg_p2 w hwp]; omega
    · rw [hdeg_q2 w hwq]; omega
  have hconn : H.Connected := by
    have : Nonempty W := ⟨v⟩
    have hreach_path : ∀ (xs : List W) (hx2 : 2 ≤ xs.length)
        (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1]),
        H.Adj v xs[0] → ∀ w ∈ xs, H.Reachable v w := by
      intro xs hx2 hch hv0 w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      clear hw
      induction i with
      | zero => exact hv0.reachable
      | succ m ih => exact (ih (by omega)).trans (hch m hi).reachable
    have hreach_v : ∀ w : W, H.Reachable v w := fun w => by
      rcases hcover w with rfl | hwp | hwq
      · exact SimpleGraph.Reachable.refl _
      · exact hreach_path ps hp2 hchain_p hv_p0 w hwp
      · exact hreach_path qs hq2 hchain_q hv_q0 w hwq
    exact ⟨fun a b => (hreach_v a).symm.trans (hreach_v b)⟩
  have hcomp1 : graphCompCount H = 1 :=
    (rotationSystem_basic_and_bridge_laws H).right.left.mpr hconn
  have hF1 : faceCount R = 1 := by unfold faceCount; omega
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  omega

private lemma crossing_deg_path_helper {W : Type u}
    (v a0 a1 a2 a3 : W) (xs ys : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup)
    (hvnx : v ∉ xs) (hdxy : ∀ x ∈ xs, x ∉ ys)
    (hdisj_end : ∀ (i : ℕ) (hi : i < xs.length),
      (xs[i] = a0 ∨ xs[i] = a1 ∨ xs[i] = a2 ∨ xs[i] = a3) → i = 0 ∨ i = xs.length - 1)
    (i : ℕ) (hi : i < xs.length) (w : W)
    (h : spokeAdj v a0 a1 a2 a3 xs[i] w ∨ pathAdj xs xs[i] w ∨ pathAdj ys xs[i] w) :
    (w = if i = 0 then v else xs[i - 1]) ∨
    (w = if hl : i + 1 < xs.length then xs[i + 1] else v) := by
  rcases h with (⟨hxv, -⟩ | ⟨hwv, hmem4⟩) | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact absurd (hxv ▸ List.getElem_mem hi) hvnx
  · rcases hdisj_end i hi hmem4 with rfl | hlast
    · left; rw [hwv]; simp
    · right; have hnl : ¬ i + 1 < xs.length := by omega
      rw [hwv]; simp [hnl]
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hki : k.val = i := (List.Nodup.getElem_inj_iff hx_nd).mp h1.symm
      right; have hl : i + 1 < xs.length := by omega
      simp only [dite_eq_left hl]
      exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
    · have hki : k.val + 1 = i := (List.Nodup.getElem_inj_iff hx_nd).mp h1.symm
      left; have hn0 : i ≠ 0 := by omega
      simp only [ite_eq_right hn0]
      exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
  · rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      exact absurd (List.getElem_mem _) (hdxy _ (h1 ▸ List.getElem_mem hi))

/-- Standalone contradiction from two crossing vertex-disjoint simple paths joining opposite pairs
`(d0, d2)` and `(d1, d3)` around a degree-`5` vertex `v` in a planar rotation system `R`. -/
private lemma crossing_kempe_false {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : GraphRotationSystem H) (hplan : eulerGenus R = 0)
    (v : W) (d0 : H.Dart)
    (hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v)
    (hp_per : R.rot^[5] d0 = d0)
    (hd_inj : ∀ i j : Fin 5, R.rot^[i.val] d0 = R.rot^[j.val] d0 → i = j)
    (ps qs : List W) (hp2 : 2 ≤ ps.length) (hq2 : 2 ≤ qs.length)
    (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : v ∉ ps) (hv_not_q : v ∉ qs) (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hp_adj : ∀ (i : ℕ) (hi : i + 1 < ps.length), H.Adj ps[i] ps[i + 1])
    (hq_adj : ∀ (j : ℕ) (hj : j + 1 < qs.length), H.Adj qs[j] qs[j + 1])
    (hp0 : ps[0]'(by omega) = (R.rot^[0] d0).snd)
    (hpl : ps[ps.length - 1]'(by omega) = (R.rot^[2] d0).snd)
    (hq0 : qs[0]'(by omega) = (R.rot^[1] d0).snd)
    (hql : qs[qs.length - 1]'(by omega) = (R.rot^[3] d0).snd) :
    False := by
  let a (k : Fin 5) : W := (R.rot^[k.val] d0).snd
  have hva : ∀ k : Fin 5, H.Adj v (a k) := fun k => hfst_i k.val ▸ (R.rot^[k.val] d0).adj
  have ha_ne_v : ∀ k : Fin 5, a k ≠ v := fun k => (H.ne_of_adj (hva k)).symm
  have ha_inj : Function.Injective a := fun i j h =>
    hd_inj i j (SimpleGraph.Dart.ext _ _ (Prod.ext ((hfst_i i.val).trans (hfst_i j.val).symm) h))
  let Hc := crossingSubgraph v (a 0) (a 1) (a 2) (a 3) ps qs
    (fun i hi => H.ne_of_adj (hp_adj i hi)) (fun j hj => H.ne_of_adj (hq_adj j hj))
    ⟨ha_ne_v 0, ha_ne_v 1, ha_ne_v 2, ha_ne_v 3⟩
  have hle_c : Hc ≤ H := fun x y h => by
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
    · rcases h with rfl | rfl | rfl | rfl <;> exact hva _
    · rcases h with rfl | rfl | rfl | rfl <;> exact (hva _).symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_adj i.val (Nat.add_lt_of_lt_sub i.isLt)
      · exact (hp_adj i.val (Nat.add_lt_of_lt_sub i.isLt)).symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq_adj i.val (Nat.add_lt_of_lt_sub i.isLt)
      · exact (hq_adj i.val (Nat.add_lt_of_lt_sub i.isLt)).symm
  obtain ⟨Rc, hgc, hord_c⟩ :=
    exists_rot_of_le (H.edgeFinset.card - Hc.edgeFinset.card) R hle_c rfl
  have hgc0 : eulerGenus Rc = 0 := by omega
  have hp0' : ps[0]'(by omega) = a 0 := hp0
  have hpl' : ps[ps.length - 1]'(by omega) = a 2 := hpl
  have hq0' : qs[0]'(by omega) = a 1 := hq0
  have hql' : qs[qs.length - 1]'(by omega) = a 3 := hql
  let VH : Finset W := insert v (ps.toFinset ∪ qs.toFinset)
  have hclosed_VH : ∀ x y : W, Hc.Adj x y → (x ∈ VH ↔ y ∈ VH) := by
    have hmem_of : ∀ x y : W, Hc.Adj x y → x ∈ VH := fun x y h => by
      rcases h with (⟨rfl, -⟩ | ⟨-, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
      · exact Finset.mem_insert_self _ _
      · rcases h with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (List.mem_toFinset.mpr (hp0' ▸ List.getElem_mem (by omega))))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (List.mem_toFinset.mpr (hq0' ▸ List.getElem_mem (by omega))))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (List.mem_toFinset.mpr (hpl' ▸ List.getElem_mem (by omega))))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (List.mem_toFinset.mpr (hql' ▸ List.getElem_mem (by omega))))
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (List.mem_toFinset.mpr (List.getElem_mem _)))
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.getElem_mem _)))
    exact fun x y h => ⟨fun _ => hmem_of y x h.symm, fun _ => hmem_of x y h⟩
  have hsp_VH := split_closed_subset Rc VH hclosed_VH
  let Hsub := Hc.induce (VH : Set W)
  let Rsub := restrictClosedRot Rc VH hclosed_VH
  have hgsub0 : eulerGenus Rsub = 0 := by
    have h := hsp_VH.right.right.right.right
    change eulerGenus Rc = eulerGenus Rsub + _ at h
    omega
  let v_s : ↥(VH : Set W) := ⟨v, Finset.mem_insert_self _ _⟩
  let ps_s : List ↥(VH : Set W) := ps.attach.map fun x =>
    ⟨x.val, Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr x.property))⟩
  let qs_s : List ↥(VH : Set W) := qs.attach.map fun x =>
    ⟨x.val, Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr x.property))⟩
  have hps_s_val : ps_s.map Subtype.val = ps := by simp [ps_s, List.map_map]
  have hqs_s_val : qs_s.map Subtype.val = qs := by simp [qs_s, List.map_map]
  have hps_s_len : ps_s.length = ps.length := by simp [ps_s]
  have hqs_s_len : qs_s.length = qs.length := by simp [qs_s]
  have hps_s_get : ∀ (i : ℕ) (hi : i < ps_s.length), (ps_s[i]).val = ps[i]'(by omega) := by
    intro i hi; simp [ps_s]
  have hqs_s_get : ∀ (j : ℕ) (hj : j < qs_s.length), (qs_s[j]).val = qs[j]'(by omega) := by
    intro j hj; simp [qs_s]
  have hHc_a4 : ¬ Hc.Adj v (a 4) := by
    intro hadj
    rcases hadj with (⟨-, h⟩ | ⟨h, -⟩) | ⟨i, h⟩ | ⟨i, h⟩
    · rcases h with h | h | h | h
      · exact absurd (ha_inj h) (by decide)
      · exact absurd (ha_inj h) (by decide)
      · exact absurd (ha_inj h) (by decide)
      · exact absurd (ha_inj h) (by decide)
    · exact ha_ne_v 4 h
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hv_not_p (h1 ▸ List.getElem_mem _)
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hv_not_q (h1 ▸ List.getElem_mem _)
  have hrot_hit : ∀ (k : Fin 4) (hvk : Hc.Adj v (a ⟨k.val, by omega⟩))
      (hvn : Hc.Adj v (a ⟨(k.val + 1) % 4, by omega⟩)),
      Rc.rot ⟨(v, a ⟨k.val, by omega⟩), hvk⟩ =
        ⟨(v, a ⟨(k.val + 1) % 4, by omega⟩), hvn⟩ := by
    intro k hvk hvn
    obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := hord_c ⟨(v, a ⟨k.val, by omega⟩), hvk⟩
    have hd_k : (⟨(v, a ⟨k.val, by omega⟩), hle_c hvk⟩ : H.Dart) =
        R.rot^[k.val] d0 := SimpleGraph.Dart.ext _ _ (Prod.ext (hfst_i k.val).symm rfl)
    have hm_step : m = if k.val = 3 then 2 else 1 := by
      by_cases hk3 : k.val = 3
      · rw [ite_eq_left hk3]
        have hm_ne1 : m ≠ 1 := by
          intro h1; subst h1
          have h1eq : (R.rot (R.rot^[3] d0)).toProd =
              (Rc.rot ⟨(v, a ⟨k.val, by omega⟩), hvk⟩).toProd := by
            rw [← hm_eq, hd_k, hk3]; rfl
          have h4adj : Hc.Adj (R.rot^[4] d0).fst (R.rot^[4] d0).snd := by
            have hstep4 : R.rot (R.rot^[3] d0) = R.rot^[4] d0 := rfl
            rw [← hstep4]
            have hfst4 : (R.rot (R.rot^[3] d0)).fst =
                (Rc.rot ⟨(v, a ⟨k.val, by omega⟩), hvk⟩).fst := congrArg Prod.fst h1eq
            have hsnd4 : (R.rot (R.rot^[3] d0)).snd =
                (Rc.rot ⟨(v, a ⟨k.val, by omega⟩), hvk⟩).snd := congrArg Prod.snd h1eq
            rw [hfst4, hsnd4]
            exact (Rc.rot _).adj
          rw [hfst_i 4] at h4adj; exact hHc_a4 h4adj
        have hm_le2 : m ≤ 2 := by
          by_contra hgt
          have h2 := hm_min 2 (by decide) (by omega)
          rw [hd_k, ← Function.iterate_add_apply, hk3, hp_per] at h2
          have h0fst : d0.fst = v := hfst_i 0
          rw [h0fst] at h2
          exact h2 (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
        omega
      · rw [ite_eq_right hk3]
        by_contra hne1
        have h1 := hm_min 1 (by decide) (by omega)
        rw [hd_k, ← Function.iterate_add_apply] at h1
        have hnext_adj : Hc.Adj (R.rot^[1 + k.val] d0).fst
            (R.rot^[1 + k.val] d0).snd := by
          rw [hfst_i (1 + k.val)]
          have hklt : k.val < 4 := k.isLt
          have h1eq : (⟨1 + k.val, by omega⟩ : Fin 5) = ⟨(k.val + 1) % 4, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          change Hc.Adj v (a ⟨1 + k.val, by omega⟩)
          rw [h1eq]; exact hvn
        exact h1 hnext_adj
    apply SimpleGraph.Dart.ext
    rw [← hm_eq, hd_k, hm_step]
    rcases k with ⟨kv, hkv⟩
    rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3) with rfl | rfl | rfl | rfl
    · exact Prod.ext (hfst_i 1) rfl
    · exact Prod.ext (hfst_i 2) rfl
    · exact Prod.ext (hfst_i 3) rfl
    · dsimp only
      have h5 : R.rot^[2] (R.rot^[3] d0) = d0 := by
        rw [← Function.iterate_add_apply]; exact hp_per
      exact Prod.ext ((congrArg (fun d : H.Dart => d.fst) h5).trans (hfst_i 0))
        (congrArg (fun d : H.Dart => d.snd) h5)
  have hlast_s : ∀ {xs : List W} {xs_s : List ↥(VH : Set W)} {x : W}
      (hx2 : 2 ≤ xs.length) (hlen : xs_s.length = xs.length)
      (hget : ∀ (i : ℕ) (hi : i < xs_s.length), (xs_s[i]).val = xs[i]'(by omega)),
      xs[xs.length - 1]'(by omega) = x → (xs_s[xs_s.length - 1]'(by omega)).val = x :=
    fun hx2 hlen hget hl =>
      (hget _ (by omega)).trans ((getElem_congr_idx (w := (by omega)) (by omega)).trans hl)
  have hp0_s : (ps_s[0]'(by omega)).val = a 0 := (hps_s_get 0 (by omega)).trans hp0'
  have hpl_s : (ps_s[ps_s.length - 1]'(by omega)).val = a 2 :=
    hlast_s hp2 hps_s_len hps_s_get hpl'
  have hq0_s : (qs_s[0]'(by omega)).val = a 1 := (hqs_s_get 0 (by omega)).trans hq0'
  have hql_s : (qs_s[qs_s.length - 1]'(by omega)).val = a 3 :=
    hlast_s hq2 hqs_s_len hqs_s_get hql'
  have hva_c : ∀ k : Fin 4, Hc.Adj v (a ⟨k.val, by omega⟩) := fun k => by
    rcases k with ⟨kv, hkv⟩
    rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
  have hv_end_s : ∀ {x : ↥(VH : Set W)} (k : Fin 4), x.val = a ⟨k.val, by omega⟩ →
      Hsub.Adj v_s x := fun {x} k hx => by change Hc.Adj v x.val; rw [hx]; exact hva_c k
  have hv_p0_s : Hsub.Adj v_s (ps_s[0]'(by omega)) := hv_end_s 0 hp0_s
  have hv_pl_s : Hsub.Adj v_s (ps_s[ps_s.length - 1]'(by omega)) := hv_end_s 2 hpl_s
  have hv_q0_s : Hsub.Adj v_s (qs_s[0]'(by omega)) := hv_end_s 1 hq0_s
  have hv_ql_s : Hsub.Adj v_s (qs_s[qs_s.length - 1]'(by omega)) := hv_end_s 3 hql_s
  have hrot_sub : ∀ (k : Fin 4) {u w : ↥(VH : Set W)}
      (hu : u.val = a ⟨k.val, by omega⟩) (hw : w.val = a ⟨(k.val + 1) % 4, by omega⟩)
      (hvu : Hsub.Adj v_s u) (hvw : Hsub.Adj v_s w),
      Rsub.rot ⟨(v_s, u), hvu⟩ = ⟨(v_s, w), hvw⟩ := by
    intro k u w hu hw hvu hvw
    apply SimpleGraph.Dart.ext; apply Prod.ext
    · exact Subtype.ext (Rc.rot_fst _)
    · apply Subtype.ext
      have h := hrot_hit k (hva_c k) (hva_c ⟨(k.val + 1) % 4, by omega⟩)
      have heq_in : (⟨(v, u.val), hvu⟩ : Hc.Dart) =
          ⟨(v, a ⟨k.val, by omega⟩), hva_c k⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl hu)
      exact (congrArg (fun d : Hc.Dart => d.snd) ((congrArg Rc.rot heq_in).trans h)).trans hw.symm
  have hdeg_lift : ∀ {xs : List W} {xs_s : List ↥(VH : Set W)}
      (hlen : xs_s.length = xs.length)
      (hget : ∀ (i : ℕ) (hi : i < xs_s.length), (xs_s[i]).val = xs[i]'(by omega))
      (i : ℕ) (hi : i < xs_s.length) (w : ↥(VH : Set W)),
      ((w.val = if i = 0 then v else xs[i - 1]) ∨
        (w.val = if hl : i + 1 < xs.length then xs[i + 1] else v)) →
      (w = if i = 0 then v_s else xs_s[i - 1]) ∨
      (w = if hl : i + 1 < xs_s.length then xs_s[i + 1] else v_s) := by
    intro xs xs_s hlen hget i hi w h1
    rcases h1 with hL | hR
    · left; apply Subtype.ext; rw [hL]
      by_cases h0 : i = 0
      · simp [h0, v_s]
      · simp [h0, hget (i - 1) (by omega)]
    · right; apply Subtype.ext; rw [hR]
      by_cases hl : i + 1 < xs_s.length
      · have hl' : i + 1 < xs.length := by omega
        simp [hl, hl', hget (i + 1) hl]
      · have hl' : ¬ i + 1 < xs.length := by omega
        simp [hl, hl', v_s]
  have hdisj_end_p : ∀ (i : ℕ) (hi : i < ps.length),
      (ps[i] = a 0 ∨ ps[i] = a 1 ∨ ps[i] = a 2 ∨ ps[i] = a 3) → i = 0 ∨ i = ps.length - 1 := by
    intro i hi h
    rcases h with h | h | h | h
    · left; exact (List.Nodup.getElem_inj_iff hp_nd).mp (h.trans hp0'.symm)
    · exact absurd (hq0' ▸ List.getElem_mem (by omega)) (hdisj _ (h ▸ List.getElem_mem hi))
    · right; exact (List.Nodup.getElem_inj_iff hp_nd).mp (h.trans hpl'.symm)
    · exact absurd (hql' ▸ List.getElem_mem (by omega)) (hdisj _ (h ▸ List.getElem_mem hi))
  have hdisj_end_q : ∀ (j : ℕ) (hj : j < qs.length),
      (qs[j] = a 0 ∨ qs[j] = a 1 ∨ qs[j] = a 2 ∨ qs[j] = a 3) → j = 0 ∨ j = qs.length - 1 := by
    intro j hj h
    rcases h with h | h | h | h
    · exact absurd (h ▸ List.getElem_mem hj) (hdisj _ (hp0' ▸ List.getElem_mem (by omega)))
    · left; exact (List.Nodup.getElem_inj_iff hq_nd).mp (h.trans hq0'.symm)
    · exact absurd (h ▸ List.getElem_mem hj) (hdisj _ (hpl' ▸ List.getElem_mem (by omega)))
    · right; exact (List.Nodup.getElem_inj_iff hq_nd).mp (h.trans hql'.symm)
  have hg1 : eulerGenus Rsub = 1 :=
    crossing_paths_eulerGenus_eq_one Rsub v_s ps_s qs_s (by omega) (by omega)
      (List.Nodup.of_map Subtype.val (hps_s_val ▸ hp_nd))
      (List.Nodup.of_map Subtype.val (hqs_s_val ▸ hq_nd))
      (fun h => hv_not_p (hps_s_val ▸ List.mem_map_of_mem h))
      (fun h => hv_not_q (hqs_s_val ▸ List.mem_map_of_mem h))
      (fun x hxp hxq => hdisj x.val (hps_s_val ▸ List.mem_map_of_mem hxp)
        (hqs_s_val ▸ List.mem_map_of_mem hxq))
      (fun w => by
        rcases Finset.mem_insert.mp w.property with hwv | hwu
        · exact Or.inl (Subtype.ext hwv)
        · rcases Finset.mem_union.mp hwu with hwp | hwq
          · right; left
            exact List.mem_map.mpr ⟨⟨w.val, List.mem_toFinset.mp hwp⟩, List.mem_attach _ _,
              Subtype.ext rfl⟩
          · right; right
            exact List.mem_map.mpr ⟨⟨w.val, List.mem_toFinset.mp hwq⟩, List.mem_attach _ _,
              Subtype.ext rfl⟩)
      (fun i hi => Or.inr (Or.inl ⟨⟨i, by omega⟩, Or.inl ⟨hps_s_get i (by omega),
        hps_s_get (i + 1) hi⟩⟩))
      (fun j hj => Or.inr (Or.inr ⟨⟨j, by omega⟩, Or.inl ⟨hqs_s_get j (by omega),
        hqs_s_get (j + 1) hj⟩⟩))
      hv_p0_s hv_pl_s hv_q0_s hv_ql_s
      (fun w hw => by
        rcases hw with (⟨-, h⟩ | ⟨-, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
        · rcases h with h | h | h | h
          · exact Or.inl (Subtype.ext (h.trans hp0_s.symm))
          · exact Or.inr (Or.inr (Or.inl (Subtype.ext (h.trans hq0_s.symm))))
          · exact Or.inr (Or.inl (Subtype.ext (h.trans hpl_s.symm)))
          · exact Or.inr (Or.inr (Or.inr (Subtype.ext (h.trans hql_s.symm))))
        · rcases h with h | h | h | h
          · exact absurd h.symm (ha_ne_v 0)
          · exact absurd h.symm (ha_ne_v 1)
          · exact absurd h.symm (ha_ne_v 2)
          · exact absurd h.symm (ha_ne_v 3)
        · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            · change v = _ at h1; exact absurd (h1 ▸ List.getElem_mem _) hv_not_p
        · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            · change v = _ at h1; exact absurd (h1 ▸ List.getElem_mem _) hv_not_q)
      (fun i hi w hw => by
        have hw0 : Hc.Adj (ps[i]'(by omega)) w.val := by simpa [hps_s_get i hi] using hw
        exact hdeg_lift hps_s_len hps_s_get i hi w
          (crossing_deg_path_helper v (a 0) (a 1) (a 2) (a 3) ps qs hp2 hp_nd hv_not_p
            hdisj hdisj_end_p i (by omega) w.val hw0))
      (fun j hj w hw => by
        have hw' : spokeAdj v (a 0) (a 1) (a 2) (a 3) (qs[j]'(by omega)) w.val ∨
            pathAdj qs (qs[j]'(by omega)) w.val ∨ pathAdj ps (qs[j]'(by omega)) w.val := by
          have h0 : Hc.Adj (qs[j]'(by omega)) w.val := by simpa [hqs_s_get j hj] using hw
          rcases h0 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        exact hdeg_lift hqs_s_len hqs_s_get j hj w
          (crossing_deg_path_helper v (a 0) (a 1) (a 2) (a 3) qs ps hq2 hq_nd hv_not_q
            (fun x hxq hxp => hdisj x hxp hxq) hdisj_end_q j (by omega) w.val hw'))
      (hrot_sub 0 hp0_s hq0_s hv_p0_s hv_q0_s)
      (hrot_sub 1 hq0_s hpl_s hv_q0_s hv_pl_s)
      (hrot_sub 2 hpl_s hql_s hv_pl_s hv_ql_s)
      (hrot_sub 3 hql_s hp0_s hv_ql_s hv_p0_s)
  omega

private def kempeGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin 5) (c₁ c₂ : Fin 5) :
    SimpleGraph ↥((Finset.univ.erase v : Finset V) : Set V) where
  Adj x y := G.Adj x.val y.val ∧ (col x = c₁ ∨ col x = c₂) ∧ (col y = c₁ ∨ col y = c₂)
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.right, h.right.left⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.val h.left⟩

private lemma colorable_extend_vertex {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {k : ℕ}
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin k)
    (hcol : ∀ x y, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Adj x y → col x ≠ col y)
    (c : Fin k)
    (hc : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V), G.Adj v w.val → col w ≠ c) :
    G.Colorable k :=
  ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u = v then c else col ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩⟩)
    (fun {x y} hxy => by
      by_cases hx : x = v
      · subst hx
        have hy : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [dite_eq_right hy, ↓reduceDIte]
        exact (hc ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ hxy).symm
      · by_cases hy : y = v
        · subst hy
          simp only [dite_eq_right hx, ↓reduceDIte]
          exact hc ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩ hxy.symm
        · simp only [dite_eq_right hx, dite_eq_right hy]
          exact hcol ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
            ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ hxy)⟩

private lemma card_filter_erase_adj_eq_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).card = G.degree v := by
  rw [degree_eq_card_filter_adj]
  refine Finset.card_bij (fun w _ => w.val)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, Finset.mem_erase.mpr
      ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).right).symm, Finset.mem_univ _⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).right⟩, rfl⟩)

private lemma colorable_of_induce_erase_of_card_image_lt {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {k : ℕ}
    (C_sub : (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin k))
    (hfree : ((Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).image fun x => C_sub x).card < k) :
    G.Colorable k := by
  have hlt : ((Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).image fun x => C_sub x).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hfree
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact colorable_extend_vertex (fun x => C_sub x) (fun _ _ h => C_sub.valid h) c fun w hvw heq =>
    hc (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, heq⟩)

private lemma kempe_path_props {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {v : W}
    (col : ↥((Finset.univ.erase v : Finset W) : Set W) → Fin 5) {c₁ c₂ : Fin 5}
    {u₁ u₂ : ↥((Finset.univ.erase v : Finset W) : Set W)}
    (hu_ne : u₁ ≠ u₂) (hcu₁ : col u₁ = c₁)
    (p_raw : (kempeGraph H v col c₁ c₂).Walk u₁ u₂) :
    let p := p_raw.toPath
    let xs : List W := p.val.support.map Subtype.val
    2 ≤ xs.length ∧ xs.Nodup ∧ v ∉ xs ∧
    (∀ x ∈ p.val.support, col x = c₁ ∨ col x = c₂) ∧
    (∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1]) ∧
    xs[0]'(by simp [xs]) = u₁.val ∧
    xs[xs.length - 1]'(by simp [xs]) = u₂.val := by
  intro p xs
  have hnd : xs.Nodup := p.property.support_nodup.map Subtype.val_injective
  have hv_not : v ∉ xs := by
    intro hm; rcases List.mem_map.mp hm with ⟨x, -, hx⟩
    exact (Finset.mem_erase.mp x.property).left hx
  have hcols : ∀ x ∈ p.val.support, col x = c₁ ∨ col x = c₂ := by
    have hwalk_c : ∀ {x y : ↥((Finset.univ.erase v : Finset W) : Set W)}
        (w : (kempeGraph H v col c₁ c₂).Walk x y),
        (col x = c₁ ∨ col x = c₂) → ∀ z ∈ w.support, col z = c₁ ∨ col z = c₂ := by
      intro x y w
      induction w with
      | nil =>
        intro hx z hz
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hx
      | cons hxy _ ihw =>
        intro hx z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact ihw hxy.right.right z hz
    exact hwalk_c p.val (Or.inl hcu₁)
  have hlen1 : 1 ≤ p.val.length := by
    by_contra h0
    exact hu_ne (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.val.length = 0))
  have h2 : 2 ≤ xs.length := by
    simp only [xs, List.length_map, SimpleGraph.Walk.length_support]; omega
  have hwalk_adj : ∀ {x y : ↥((Finset.univ.erase v : Finset W) : Set W)}
      (w : (kempeGraph H v col c₁ c₂).Walk x y) (i : ℕ) (hi : i + 1 < w.support.length),
      (kempeGraph H v col c₁ c₂).Adj w.support[i] w.support[i + 1] := by
    intro x y w
    induction w with
    | nil => intro i hi; simp at hi
    | @cons a b c hab q ihq =>
      intro i hi
      cases i with
      | zero =>
        cases q with
        | nil => simpa using hab
        | cons _ _ => simpa using hab
      | succ m =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
        exact ihq m (by simpa using hi)
  have hadj_H : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1] := by
    intro i hi
    have hi' : i + 1 < p.val.support.length := by simpa [xs] using hi
    simpa [xs] using (hwalk_adj p.val i hi').left
  have h0_eq : xs[0]'(by simp [xs]) = u₁.val := by simp [xs]
  have hlast_eq : xs[xs.length - 1]'(by simp [xs]) = u₂.val := by
    have hlen : p.val.support.length - 1 = p.val.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    simp only [xs, List.getElem_map, List.length_map]
    have hgv := SimpleGraph.Walk.getVert_eq_support_getElem p.val (le_refl p.val.length)
    have hidx : p.val.support[p.val.support.length - 1]'(by omega) =
        p.val.getVert p.val.length := by
      rw [hgv]; exact getElem_congr_idx (w := (by omega)) hlen
    rw [hidx]
    exact congrArg Subtype.val (SimpleGraph.Walk.getVert_length p.val)
  exact ⟨h2, hnd, hv_not, hcols, hadj_H, h0_eq, hlast_eq⟩

/-- Helper: given a proper `5`-coloring `col` of `G` minus `v`, if two distinct neighbors `a, b`
of `v` with distinct colors `col a ≠ col b` are NOT connected by a `{col a, col b}`-colored Kempe
path in `G \ {v}`, then swapping `col a ↔ col b` on the Kempe component of `a` yields a proper
`5`-coloring of `G`. -/
private lemma kempe_recolor_of_not_reachable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V}
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin 5)
    (hcol : ∀ x y, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Adj x y → col x ≠ col y)
    {a b : ↥((Finset.univ.erase v : Finset V) : Set V)}
    (hab_col : col a ≠ col b)
    (huniv_col : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V),
      G.Adj v w.val → col w = col a → w = a)
    (huniv_col_b : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V),
      G.Adj v w.val → col w = col b → w = b)
    (hnot_k : ¬ (kempeGraph G v col (col a) (col b)).Reachable a b) :
    G.Colorable 5 := by
  classical
  let S : Finset V := Finset.univ.erase v
  let K := kempeGraph G v col (col a) (col b)
  let col' : ↥(S : Set V) → Fin 5 := fun x =>
    if K.Reachable a x then (if col x = col a then col b else col a) else col x
  have hcol'_in : ∀ x : ↥(S : Set V), K.Reachable a x → col x = col a ∨ col x = col b := by
    have hwalk : ∀ {x y : ↥(S : Set V)} (w : K.Walk x y),
        (col x = col a ∨ col x = col b) → col y = col a ∨ col y = col b := by
      intro x y w
      induction w with
      | nil => exact id
      | cons hxy _ ih => intro _; exact ih hxy.right.right
    intro x hx
    obtain ⟨q⟩ := hx
    exact hwalk q (Or.inl rfl)
  have hcol'_valid : ∀ x y : ↥(S : Set V), G.Adj x.val y.val → col' x ≠ col' y := by
    intro x y hxy
    have hxy_ne : col x ≠ col y := hcol x y hxy
    by_cases hrx : K.Reachable a x <;> by_cases hry : K.Reachable a y
    · simp only [col', ite_eq_left hrx, ite_eq_left hry]
      rcases hcol'_in x hrx with hx | hx <;> rcases hcol'_in y hry with hy | hy
      · exact absurd (hx.trans hy.symm) hxy_ne
      · simp [hx, hy, hab_col.symm]
      · simp [hx, hy, hab_col, hab_col.symm]
      · exact absurd (hx.trans hy.symm) hxy_ne
    · simp only [col', ite_eq_left hrx, ite_eq_right hry]
      have hy_not : ¬ (col y = col a ∨ col y = col b) := fun hy =>
        hry (hrx.trans (SimpleGraph.Adj.reachable (G := K) ⟨hxy, hcol'_in x hrx, hy⟩))
      split_ifs <;> intro h <;> exact hy_not (by simp [h])
    · simp only [col', ite_eq_right hrx, ite_eq_left hry]
      have hx_not : ¬ (col x = col a ∨ col x = col b) := fun hx =>
        hrx (hry.trans (SimpleGraph.Adj.reachable (G := K) ⟨hxy.symm, hcol'_in y hry, hx⟩))
      split_ifs <;> intro h <;> exact hx_not (by simp [h])
    · simp only [col', ite_eq_right hrx, ite_eq_right hry]; exact hxy_ne
  have hfree : ∀ w : ↥(S : Set V), G.Adj v w.val → col' w ≠ col a := by
    intro w hvw
    by_cases hrw : K.Reachable a w
    · simp only [col', ite_eq_left hrw]
      rcases hcol'_in w hrw with hw | hw
      · simp [hw, hab_col.symm]
      · have hwb : w = b := huniv_col_b w hvw hw
        have hrb : K.Reachable a b := hwb ▸ hrw
        exact absurd hrb hnot_k
    · simp only [col', ite_eq_right hrw]
      intro hwa
      have hwa_eq : w = a := huniv_col w hvw hwa
      have hra : K.Reachable a w := hwa_eq.symm ▸ SimpleGraph.Reachable.refl a
      exact hrw hra
  exact colorable_extend_vertex col' hcol'_valid (col a) hfree

/-- P. J. Heawood's (1890) Planar Five-Color Theorem: every finite simple combinatorially planar
graph is properly `5`-colorable (proved purely combinatorially via rotation systems, zero
topology). -/
theorem heawood_planar_five_colorable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCombPlanar G) :
    G.Colorable 5 := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → IsCombPlanar H → H.Colorable 5 from
    h (Fintype.card V) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard ⟨R, hplan⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨SimpleGraph.Coloring.mk (fun x => hE.elim x) (fun {x} _ => hE.elim x)⟩
    · obtain ⟨v, hdeg_v⟩ :=
        (planar_and_genus_edge_and_degree_bounds H).right.right.left ⟨R, hplan⟩ (by omega)
      let S : Finset W := Finset.univ.erase v
      obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R v
      have hg_v0 : eulerGenus R_v = 0 := by omega
      have hcard_S : Fintype.card ↥(S : Set W) < n := by
        rw [Fintype.card_subtype]
        simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, S,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega
      obtain ⟨C_sub⟩ := ih (Fintype.card ↥(S : Set W)) hcard_S (H.induce (S : Set W)) rfl
        ⟨R_v, hg_v0⟩
      let col : ↥(S : Set W) → Fin 5 := fun x => C_sub x
      have hcol : ∀ x y, (H.induce (S : Set W)).Adj x y → col x ≠ col y :=
        fun _ _ h => C_sub.valid h
      let nbrs : Finset ↥(S : Set W) := Finset.univ.filter fun w => H.Adj v w.val
      by_cases hfree : (nbrs.image col).card < 5
      · exact colorable_of_induce_erase_of_card_image_lt C_sub hfree
      · -- All 5 colors appear on `nbrs`, so `nbrs.card = 5` and `col` is injective on `nbrs`!
        have hnbr_card : nbrs.card = H.degree v := card_filter_erase_adj_eq_degree H v
        have himg_le : (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
        have hnbr5 : nbrs.card = 5 := by omega
        have himg5 : (nbrs.image col).card = 5 := by omega
        have hcol_inj : ∀ x ∈ nbrs, ∀ y ∈ nbrs, col x = col y → x = y := by
          have := (Finset.card_image_iff (s := nbrs) (f := col)).mp (by omega)
          exact fun x hx y hy h => this hx hy h
        -- Pick the 5 darts at `v` in cyclic `R.rot`-order `d0 → d1 → d2 → d3 → d4 → d0`
        have hnbr_ne : nbrs.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w0, hw0⟩ := hnbr_ne
        let d0 : H.Dart := ⟨(v, w0.val), (Finset.mem_filter.mp hw0).right⟩
        have hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v := by
          intro k; induction k with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', R.rot_fst, ihm]
        -- The `R.rot`-orbit of `d0` has size exactly `5` (all darts with tail `v`)
        have horb_card : (permOrbitFinset R.rot d0).card = 5 := by
          have hbij : (permOrbitFinset R.rot d0).card = nbrs.card := by
            refine Finset.card_bij
              (fun d hd =>
                have hf : d.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d).mp hd; exact hfst_i k
                have ha : H.Adj v d.snd := hf ▸ d.adj
                ⟨d.snd, Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, Finset.mem_univ _⟩⟩)
              (fun d hd => by
                have hf : d.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d).mp hd; exact hfst_i k
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ d.adj⟩)
              (fun d₁ hd₁ d₂ hd₂ heq => by
                have hf1 : d₁.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d₁).mp hd₁; exact hfst_i k
                have hf2 : d₂.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d₂).mp hd₂; exact hfst_i k
                exact SimpleGraph.Dart.ext _ _
                  (Prod.ext (hf1.trans hf2.symm) (congrArg Subtype.val heq)))
              (fun w hw => ⟨⟨(v, w.val), (Finset.mem_filter.mp hw).right⟩,
                R.rot_single_orbit d0 _ rfl, Subtype.ext rfl⟩)
          omega
        -- The first 5 iterates `R.rot^[0..4] d0` are pairwise distinct with `R.rot^[5] d0 = d0`.
        have hex_p : ∃ p : ℕ, 0 < p ∧ R.rot^[p] d0 = d0 := R.rot.injective.mem_periodicPts d0
        let p := Nat.find hex_p
        have hp : 0 < p ∧ R.rot^[p] d0 = d0 := Nat.find_spec hex_p
        have hp_inj : ∀ i j : ℕ, i < p → j < p → R.rot^[i] d0 = R.rot^[j] d0 → i = j := by
          intro i j hi hj heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex_p (by omega)
              ⟨by omega, perm_iterate_sub_eq_self R.rot (by omega) heq⟩
          · exact Nat.find_min hex_p (by omega)
              ⟨by omega, perm_iterate_sub_eq_self R.rot (by omega) heq.symm⟩
        have hp_eq5 : p = 5 := by
          have himg : permOrbitFinset R.rot d0 =
              (Finset.univ : Finset (Fin p)).image (fun i => R.rot^[i.val] d0) := by
            ext d
            rw [mem_permOrbitFinset_iff, Finset.mem_image]
            constructor
            · rintro ⟨k, rfl⟩
              have hmod : R.rot^[k] d0 = R.rot^[k % p] d0 := by
                have hdiv := (Nat.div_add_mod k p).symm
                have hfix : ∀ t : ℕ, R.rot^[p * t] d0 = d0 := by
                  intro t; induction t with
                  | zero => rfl
                  | succ t iht =>
                    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iht, hp.right]
                calc R.rot^[k] d0 = R.rot^[k % p + p * (k / p)] d0 := by rw [add_comm, ← hdiv]
                  _ = R.rot^[k % p] (R.rot^[p * (k / p)] d0) := Function.iterate_add_apply ..
                  _ = R.rot^[k % p] d0 := by rw [hfix]
              exact ⟨⟨k % p, Nat.mod_lt k hp.left⟩, Finset.mem_univ _, hmod.symm⟩
            · rintro ⟨i, -, rfl⟩; exact ⟨i.val, rfl⟩
          have hc : (permOrbitFinset R.rot d0).card = p := by
            rw [himg, Finset.card_image_of_injective _ (fun i j h =>
              Fin.ext (hp_inj i.val j.val i.isLt j.isLt h)), Finset.card_univ, Fintype.card_fin]
          omega
        have hd_inj : ∀ i j : Fin 5, R.rot^[i.val] d0 = R.rot^[j.val] d0 → i = j :=
          fun i j h => Fin.ext (hp_inj i.val j.val (by omega) (by omega) h)
        let v_of (k : Fin 5) : ↥(S : Set W) :=
          have ha : H.Adj v (R.rot^[k.val] d0).snd :=
            hfst_i k.val ▸ (R.rot^[k.val] d0).adj
          ⟨(R.rot^[k.val] d0).snd,
            Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, Finset.mem_univ _⟩⟩
        have hv_mem : ∀ k : Fin 5, v_of k ∈ nbrs := fun k =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst_i k.val ▸ (R.rot^[k.val] d0).adj⟩
        have hv_inj : Function.Injective v_of := fun i j h => by
          apply hd_inj
          exact SimpleGraph.Dart.ext _ _ (Prod.ext ((hfst_i i.val).trans (hfst_i j.val).symm)
            (congrArg Subtype.val h))
        let a0 := v_of 0; let a1 := v_of 1; let a2 := v_of 2; let a3 := v_of 3
        have hcol_ne : ∀ i j : Fin 5, i ≠ j → col (v_of i) ≠ col (v_of j) :=
          fun i j hij h => hij (hv_inj (hcol_inj _ (hv_mem i) _ (hv_mem j) h))
        -- Kempe graphs for pairs `(a0, a2)` and `(a1, a3)`
        let K02 := kempeGraph H v col (col a0) (col a2)
        let K13 := kempeGraph H v col (col a1) (col a3)
        by_cases hk02 : K02.Reachable a0 a2
        · by_cases hk13 : K13.Reachable a1 a3
          · -- Crossing Kempe paths `(a0, a2)` and `(a1, a3)` contradict `eulerGenus R = 0`.
            exfalso
            obtain ⟨p_raw⟩ := hk02
            obtain ⟨q_raw⟩ := hk13
            have ha0_ne_a2 : a0 ≠ a2 := fun h => absurd (hv_inj h) (by decide)
            have ha1_ne_a3 : a1 ≠ a3 := fun h => absurd (hv_inj h) (by decide)
            obtain ⟨hp2, hp_nd, hv_not_p, hp_cols, hp_adj_H, hp0_eq, hplast_eq⟩ :=
              kempe_path_props col ha0_ne_a2 rfl p_raw
            obtain ⟨hq2, hq_nd, hv_not_q, hq_cols, hq_adj_H, hq0_eq, hqlast_eq⟩ :=
              kempe_path_props col ha1_ne_a3 rfl q_raw
            have hdisj : ∀ x ∈ p_raw.toPath.val.support.map Subtype.val,
                x ∉ q_raw.toPath.val.support.map Subtype.val := by
              intro x hxp hxq
              rcases List.mem_map.mp hxp with ⟨u, hup, rfl⟩
              rcases List.mem_map.mp hxq with ⟨u', huq, hu_eq⟩
              have heq : u = u' := Subtype.ext hu_eq.symm
              subst heq
              rcases hp_cols u hup with h1 | h1 <;> rcases hq_cols u huq with h2 | h2
              · exact hcol_ne 0 1 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 0 3 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 2 1 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 2 3 (by decide) (h1.symm.trans h2)
            exact crossing_kempe_false R hplan v d0 hfst_i (hp_eq5 ▸ hp.right) hd_inj
              _ _ hp2 hq2 hp_nd hq_nd hv_not_p hv_not_q hdisj hp_adj_H hq_adj_H
              hp0_eq hplast_eq hq0_eq hqlast_eq
          · -- Swap `{c1, c3}` on `K13`-component of `a1`!
            exact kempe_recolor_of_not_reachable col hcol (hcol_ne 1 3 (by decide))
              (fun w hvw hw1 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
                a1 (hv_mem 1) hw1)
              (fun w hvw hw3 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
                a3 (hv_mem 3) hw3) hk13
        · -- Swap `{c0, c2}` on `K02`-component of `a0`!
          exact kempe_recolor_of_not_reachable col hcol (hcol_ne 0 2 (by decide))
            (fun w hvw hw0 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
              a0 (hv_mem 0) hw0)
            (fun w hvw hw2 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
              a2 (hv_mem 2) hw2) hk02

/-- Computable zero-`Real` Heawood number `heawoodNumber g = ⌊(7 + √(1 + 48 g)) / 2⌋`. -/
@[expose] def heawoodNumber (g : ℕ) : ℕ :=
  (7 + Nat.sqrt (1 + 48 * g)) / 2

/-- P. J. Heawood's (1890) positive-genus map-coloring theorem (`0 Real`, all `g ≥ 1`) and exact
toroidal `7`-color sharpness on `K_7`. -/
theorem heawood_positive_genus_colorable_and_torus_sharp :
    (∀ g h : ℕ, 1 ≤ g → 1 ≤ h →
      (heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1)) ∧
      (6 * (h - 1) + 12 * (g - 1) < h * (h - 1) → heawoodNumber g ≤ h)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G) {g h : ℕ},
      1 ≤ g → eulerGenus R ≤ g → heawoodNumber g ≤ h →
      (1 ≤ Fintype.card V → ∃ v : V, G.degree v < h) ∧ G.Colorable h) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G),
      eulerGenus R ≤ 1 → G.Colorable 7) ∧
    heawoodNumber 1 = 7 ∧ heawoodNumber 2 = 8 ∧ heawoodNumber 3 = 9 ∧
    (⊤ : SimpleGraph (Fin 7)).Colorable 7 ∧ ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
  have harith : ∀ g h : ℕ, 1 ≤ g → 1 ≤ h →
      (heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1)) ∧
      (6 * (h - 1) + 12 * (g - 1) < h * (h - 1) → heawoodNumber g ≤ h) := by
    intro g h hg1 hh1
    have hsq_ge7 : 7 ≤ Nat.sqrt (1 + 48 * g) := by
      rw [Nat.le_sqrt]; omega
    have hH_ge7 : 7 ≤ heawoodNumber g := by unfold heawoodNumber; omega
    have hiff : heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1) := by
      by_cases hh7 : h < 7
      · constructor
        · intro hle; omega
        · intro hlt; nlinarith
      · have hh_ge7 : 7 ≤ h := by omega
        have hstep1 : heawoodNumber g ≤ h ↔ Nat.sqrt (1 + 48 * g) < 2 * h - 5 := by
          unfold heawoodNumber; omega
        rw [hstep1, Nat.sqrt_lt']
        set g1 := g - 1
        have hg_eq : g = g1 + 1 := by omega
        set m := 2 * h - 5
        have hm_eq : m + 5 = 2 * h := by omega
        rw [hg_eq]
        constructor <;> (intro hlt; nlinarith)
    refine ⟨hiff, fun hweak => hiff.mpr ?_⟩
    set g1 := g - 1
    set h1 := h - 1
    have hh_eq : h = h1 + 1 := by omega
    have hh_ge7 : 7 ≤ h := by
      by_contra hlt
      have : h1 ≤ 5 := by omega
      rw [hh_eq] at hweak
      nlinarith
    have hweak' : 6 * h1 + 12 * g1 < h * h1 := hweak
    rw [hh_eq] at hweak' ⊢
    nlinarith
  have hmindeg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (R : GraphRotationSystem G) {g h : ℕ},
      1 ≤ g → eulerGenus R ≤ g → heawoodNumber g ≤ h → 1 ≤ Fintype.card V →
      ∃ v : V, G.degree v < h := by
    intro V _ _ G _ R g h hg1 hgle hHg hV1
    have hh_ge7 : 7 ≤ h := by
      have : 7 ≤ Nat.sqrt (1 + 48 * g) := by rw [Nat.le_sqrt]; omega
      unfold heawoodNumber at hHg; omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let S : Finset V := compFinset G v₀
    have hclosed := compFinset_closed G v₀
    have hsp := split_closed_subset R S hclosed
    let G₁ := G.induce (S : Set V)
    let R₁ := restrictClosedRot R S hclosed
    have hG₁_conn : G₁.Connected := connected_induce_compFinset G v₀
    have hg₁ : eulerGenus R₁ ≤ g := by
      have h := hsp.right.right.right.right
      change eulerGenus R = eulerGenus R₁ + _ at h
      omega
    have hdeg_eq : ∀ u : ↥(S : Set V), G₁.degree u = G.degree u.val := fun u => by
      rw [degree_eq_card_filter_adj, degree_eq_card_filter_adj]
      refine Finset.card_bij (fun w _ => w.val)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (hclosed u.val w (Finset.mem_filter.mp hw).right).mp u.property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩, rfl⟩)
    by_cases hC_le : Fintype.card ↥(S : Set V) ≤ h
    · have hv₀_S : v₀ ∈ (S : Set V) :=
        (mem_compFinset_iff_reachable G v₀ v₀).mpr (SimpleGraph.Reachable.refl _)
      have hlt := G₁.degree_lt_card_verts ⟨v₀, hv₀_S⟩
      rw [hdeg_eq ⟨v₀, hv₀_S⟩] at hlt
      dsimp only at hlt
      exact ⟨v₀, by omega⟩
    · have hC_ge : h + 1 ≤ Fintype.card ↥(S : Set V) := by omega
      have hC3 : 3 ≤ Fintype.card ↥(S : Set V) := by omega
      have hE_bd := (planar_and_genus_edge_and_degree_bounds G₁).right.right.right R₁ g hg1 hg₁
        hG₁_conn hC3
      by_contra hall
      push Not at hall
      have hsum_ge : h * Fintype.card ↥(S : Set V) ≤ ∑ u : ↥(S : Set V), G₁.degree u := by
        calc h * Fintype.card ↥(S : Set V) = ∑ _u : ↥(S : Set V), h := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ u : ↥(S : Set V), G₁.degree u :=
              Finset.sum_le_sum fun u _ => by rw [hdeg_eq u]; exact hall u.val
      have hsum_eq : ∑ u : ↥(S : Set V), G₁.degree u = 2 * G₁.edgeFinset.card :=
        G₁.sum_degrees_eq_twice_card_edges
      have hineq : 6 * (h + 1) + 12 * (g - 1) < h * (h + 1) :=
        (harith g h hg1 (by omega)).left.mp hHg
      nlinarith
  have hcol_g : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (R : GraphRotationSystem G) {g h : ℕ},
      1 ≤ g → eulerGenus R ≤ g → heawoodNumber g ≤ h → G.Colorable h := by
    intro V _ _ G _ R g h hg1 hgle hHg
    suffices hall : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (H : SimpleGraph W) [DecidableRel H.Adj] (R_H : GraphRotationSystem H),
        Fintype.card W = n → eulerGenus R_H ≤ g → H.Colorable h from
      hall (Fintype.card V) G R rfl hgle
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H _ R_H hcard hg_H
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
        exact ⟨SimpleGraph.Coloring.mk (fun x => hE.elim x) (fun {x} _ => hE.elim x)⟩
      · obtain ⟨v, hdeg_v⟩ := hmindeg H R_H hg1 hg_H hHg (by omega)
        let S : Finset W := Finset.univ.erase v
        obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R_H v
        have hcard_S : Fintype.card ↥(S : Set W) < n := by
          rw [Fintype.card_subtype]
          simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, S,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          omega
        obtain ⟨C_sub⟩ := ih (Fintype.card ↥(S : Set W)) hcard_S (H.induce (S : Set W)) R_v rfl
          (hg_v.trans hg_H)
        let nbrs : Finset ↥(S : Set W) := Finset.univ.filter fun w => H.Adj v w.val
        have hnbr_card : nbrs.card = H.degree v := card_filter_erase_adj_eq_degree H v
        have hfree : (nbrs.image (fun x => C_sub x)).card < h :=
          lt_of_le_of_lt Finset.card_image_le (hnbr_card.symm ▸ hdeg_v)
        exact colorable_of_induce_erase_of_card_image_lt C_sub hfree
  have hH_val : ∀ g s : ℕ, s * s ≤ 1 + 48 * g → 1 + 48 * g < (s + 1) * (s + 1) →
      heawoodNumber g = (7 + s) / 2 := by
    intro g s hlo hhi
    unfold heawoodNumber
    have hs : Nat.sqrt (1 + 48 * g) = s := by
      have h1 : s ≤ Nat.sqrt (1 + 48 * g) := Nat.le_sqrt.mpr hlo
      have h2 : Nat.sqrt (1 + 48 * g) < s + 1 := Nat.sqrt_lt.mpr hhi
      omega
    rw [hs]
  have hH1 : heawoodNumber 1 = 7 := hH_val 1 7 (by decide) (by decide)
  have hH2 : heawoodNumber 2 = 8 := hH_val 2 9 (by decide) (by decide)
  have hH3 : heawoodNumber 3 = 9 := hH_val 3 12 (by decide) (by decide)
  refine ⟨harith, fun G _ R g h hg1 hgle hHg => ⟨hmindeg G R hg1 hgle hHg, hcol_g G R hg1 hgle hHg⟩,
    fun G _ R hle1 => hcol_g G R (g := 1) (h := 7) le_rfl hle1 (le_of_eq hH1),
    hH1, hH2, hH3,
    ⟨SimpleGraph.Coloring.mk id (fun {u v} h => h)⟩, ?_⟩
  rintro ⟨C⟩
  have hlt : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by decide
  obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 7 => C x) hlt
  exact C.valid huv hceq

end HeawoodFiveColor

/-! #### E. J. Grinberg's (1968) planar Hamiltonian theorem and `46`-vertex counterexample -/

section GrinbergTheorem

private lemma two_le_vertDeg_of_isHamiltonianCycle {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : w.IsHamiltonianCycle) (x : V) : 2 ≤ G.degree x := by
  let w' := w.rotate x (hw.mem_support x)
  have hw' : w'.IsHamiltonianCycle := hw.rotate (hw.mem_support x)
  have hlen3 : 3 ≤ w'.length := hw'.three_le_length
  have hnd : w'.edges.Nodup := hw'.isCycle.edges_nodup
  cases hw_eq : w' with
  | nil => exact absurd hw_eq hw'.ne_nil
  | @cons _ y _ hxy p =>
    have hplen : 2 ≤ p.length := by
      rw [hw_eq, SimpleGraph.Walk.length_cons] at hlen3; omega
    have hnot_in : s(x, y) ∉ p.edges := by
      rw [hw_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.left
    cases hrev_eq : p.reverse with
    | nil =>
      have hp0 : p.length = 0 := by
        have h1 : p.reverse.length = 0 := by rw [hrev_eq]; rfl
        rwa [SimpleGraph.Walk.length_reverse] at h1
      omega
    | @cons _ z _ hxz q =>
      have hxz_in : s(x, z) ∈ p.edges := by
        have h1 : s(x, z) ∈ p.reverse.edges := by
          rw [hrev_eq, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
      have hyz : y ≠ z := fun hyz_eq => hnot_in (hyz_eq ▸ hxz_in)
      have hsub : ({y, z} : Finset V) ⊆ Finset.univ.filter fun u : V => G.Adj x u := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hu with rfl | rfl
        · exact hxy
        · exact hxz
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hyz, ← degree_eq_card_filter_adj] at h2
      exact h2

private lemma rot_ne_self_of_two_le_vertDeg {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {d : G.Dart} (hdeg : 2 ≤ G.degree d.fst) : R.rot d ≠ d := by
  intro hfix
  have hfixk : ∀ k : ℕ, R.rot^[k] d = d := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hle1 : G.degree d.fst ≤ 1 := by
    have hsub : (Finset.univ.filter fun w : V => G.Adj d.fst w) ⊆ {d.snd} := by
      intro w hw
      have hadj : G.Adj d.fst w := (Finset.mem_filter.mp hw).right
      have horb := R.rot_single_orbit d ⟨(d.fst, w), hadj⟩ rfl
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot d _).mp horb
      rw [hfixk k] at hk
      exact Finset.mem_singleton.mpr (congrArg (fun z : G.Dart => z.snd) hk).symm
    rw [degree_eq_card_filter_adj]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Exact face-orbit merge under `deleteEdgeRot`: when opposite darts `duv` and `dvu` lie in
distinct `faceNext R`-orbits `Oa ≠ Ob` and `R.rot duv ≠ duv`, deleting `{u, v}` merges `Oa` and
`Ob` into a single face orbit `Om` with `Om.card + 2 = Oa.card + Ob.card`, while all other face
orbits lift bijectively preserving cardinality. -/
private lemma dartFaceSet_deleteEdgeRot_of_diff_face {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v)
    (hdiff : (⟨(v, u), huv.symm⟩ : G.Dart) ∉
      permOrbitFinset (faceNext R) ⟨(u, v), huv⟩)
    (hrot_u : R.rot ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩) :
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    let Oa := permOrbitFinset (faceNext R) duv
    let Ob := permOrbitFinset (faceNext R) dvu
    let lift : (G.deleteEdges {s(u, v)}).Dart → G.Dart :=
      fun d => ⟨d.toProd, (deleteEdge_adj_iff.mp d.adj).left⟩
    ∃ Om ∈ dartFaceSet (deleteEdgeRot R huv),
      Oa ∈ dartFaceSet R ∧ Ob ∈ dartFaceSet R ∧ Oa ≠ Ob ∧
      Om.card + 2 = Oa.card + Ob.card ∧
      ((dartFaceSet (deleteEdgeRot R huv)).erase Om).image (Finset.image lift) =
        ((dartFaceSet R).erase Oa).erase Ob := by
  intro duv dvu Oa Ob lift
  let G' := (G.deleteEdges {s(u, v)})
  let R' := deleteEdgeRot R huv
  have hne_d : duv ≠ dvu := fun h =>
    G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)
  have hlift_inj : Function.Injective lift := fun _ _ h =>
    SimpleGraph.Dart.ext _ _ (congrArg (fun d : G.Dart => d.toProd) h)
  let e : G'.Dart ≃ {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    (dartDelEquiv huv).trans (dartTwoComplEquiv hne_d)
  let φmid : Equiv.Perm (G.Dart) := faceNext R * Equiv.swap duv dvu
  let φ₂ := spliceTwoRestrict φmid hne_d
  have hfn : faceNext R' = e.symm.permCongr φ₂ := faceNext_deleteEdgeRot_eq R huv
  have horb_lift : ∀ d : G'.Dart,
      (permOrbitFinset (faceNext R') d).image lift =
        ((permOrbitFinset φmid (lift d)).erase duv).erase dvu := by
    intro d
    have h1 : permOrbitFinset (faceNext R') d = (permOrbitFinset φ₂ (e d)).image e.symm := by
      rw [hfn]
      have hpc := permOrbitFinset_permCongr e.symm φ₂ (e d)
      rwa [Equiv.symm_apply_apply] at hpc
    have hcomp : lift ∘ e.symm = fun w => w.val.val := by funext w; rfl
    rw [h1, Finset.image_image, hcomp]
    have hcomp2 : (fun w : {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} =>
        w.val.val) = Subtype.val ∘ Subtype.val := rfl
    rw [hcomp2, ← Finset.image_image]
    dsimp only [φ₂, spliceTwoRestrict]
    rw [permOrbitFinset_spliceRestrict, Finset.image_erase Subtype.val_injective,
      permOrbitFinset_spliceRestrict]
    rfl
  have hmerge : permOrbitFinset φmid duv = Oa ∪ Ob :=
    permOrbitFinset_mul_swap_eq_union (faceNext R) hdiff
  have hOa_mem : Oa ∈ dartFaceSet R := Finset.mem_image.mpr ⟨duv, Finset.mem_univ _, rfl⟩
  have hOb_mem : Ob ∈ dartFaceSet R := Finset.mem_image.mpr ⟨dvu, Finset.mem_univ _, rfl⟩
  have hOa_ne_Ob : Oa ≠ Ob := fun h =>
    hdiff (by change dvu ∈ Oa; rw [h]; exact mem_permOrbitFinset_self (faceNext R) dvu)
  have hdisj_ab : Disjoint Oa Ob := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    have h1 := (permOrbitFinset_eq_of_mem hza).symm.trans (permOrbitFinset_eq_of_mem hzb)
    exact hOa_ne_Ob h1
  let d₁ : G.Dart := R.rot duv
  have hd1_ne_duv : d₁ ≠ duv := hrot_u
  have hd1_ne_dvu : d₁ ≠ dvu := fun h =>
    G.ne_of_adj huv ((R.rot_fst duv).symm.trans (congrArg (fun x : G.Dart => x.fst) h))
  let d₀ : G'.Dart :=
    e.symm ⟨⟨d₁, hd1_ne_duv⟩, fun h => hd1_ne_dvu (congrArg Subtype.val h)⟩
  have hlift_d0 : lift d₀ = d₁ := rfl
  have hd1_in_ab : d₁ ∈ Oa ∪ Ob := by
    rw [← hmerge]
    have hstep : φmid duv = d₁ := by
      change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
      rw [Equiv.swap_apply_left]; rfl
    exact (mem_permOrbitFinset_iff φmid duv d₁).mpr ⟨1, hstep⟩
  let Om := permOrbitFinset (faceNext R') d₀
  have hOm_mem : Om ∈ dartFaceSet R' := Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩
  have hOm_lift : Om.image lift = ((Oa ∪ Ob).erase duv).erase dvu := by
    rw [horb_lift d₀, hlift_d0]
    have hsame : permOrbitFinset φmid d₁ = permOrbitFinset φmid duv :=
      permOrbitFinset_eq_of_mem (hmerge ▸ hd1_in_ab)
    rw [hsame, hmerge]
  have hOm_card : Om.card + 2 = Oa.card + Ob.card := by
    have hc1 : Om.card = (Om.image lift).card := (Finset.card_image_of_injective Om hlift_inj).symm
    have hduv_in : duv ∈ Oa ∪ Ob := Finset.mem_union_left _ (mem_permOrbitFinset_self _ _)
    have hdvu_in : dvu ∈ (Oa ∪ Ob).erase duv :=
      Finset.mem_erase.mpr ⟨hne_d.symm, Finset.mem_union_right _ (mem_permOrbitFinset_self _ _)⟩
    have hce1 := Finset.card_erase_add_one hdvu_in
    have hce2 := Finset.card_erase_add_one hduv_in
    have hcu := Finset.card_union_of_disjoint hdisj_ab
    rw [hc1, hOm_lift]
    omega
  refine ⟨Om, hOm_mem, hOa_mem, hOb_mem, hOa_ne_Ob, hOm_card, ?_⟩
  ext O
  simp only [Finset.mem_image, Finset.mem_erase, dartFaceSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨O', ⟨hO'_ne, ⟨d, rfl⟩⟩, rfl⟩
    have hnot_u : lift d ∉ Oa ∪ Ob := fun hmem => by
      have hsame : permOrbitFinset φmid (lift d) = Oa ∪ Ob :=
        (permOrbitFinset_eq_of_mem (hmerge ▸ hmem)).trans hmerge
      have heq_img : (permOrbitFinset (faceNext R') d).image lift = Om.image lift := by
        rw [horb_lift d, hsame, hOm_lift]
      exact hO'_ne (Finset.image_injective hlift_inj heq_img)
    have hnot_ab : lift d ∉ Oa ∧ lift d ∉ Ob :=
      ⟨fun h => hnot_u (Finset.mem_union_left _ h), fun h => hnot_u (Finset.mem_union_right _ h)⟩
    have hφ_eq : permOrbitFinset φmid (lift d) = permOrbitFinset (faceNext R) (lift d) :=
      permOrbitFinset_mul_swap_of_notMem_both (faceNext R) hnot_ab.left hnot_ab.right
    have hduv_not : duv ∉ permOrbitFinset (faceNext R) (lift d) := fun h =>
      hnot_ab.left (permOrbitFinset_symm h)
    have hdvu_not : dvu ∉ permOrbitFinset (faceNext R) (lift d) := fun h =>
      hnot_ab.right (permOrbitFinset_symm h)
    have hO_eq : (permOrbitFinset (faceNext R') d).image lift =
        permOrbitFinset (faceNext R) (lift d) := by
      rw [horb_lift d, hφ_eq, Finset.erase_eq_of_notMem hduv_not,
        Finset.erase_eq_of_notMem hdvu_not]
    rw [hO_eq]
    refine ⟨fun h => hnot_ab.right (h ▸ mem_permOrbitFinset_self _ _),
      fun h => hnot_ab.left (h ▸ mem_permOrbitFinset_self _ _), lift d, rfl⟩
  · rintro ⟨hO_ne_Ob, hO_ne_Oa, ⟨z, rfl⟩⟩
    have hz_not_a : z ∉ Oa := fun h => hO_ne_Oa (permOrbitFinset_eq_of_mem h)
    have hz_not_b : z ∉ Ob := fun h => hO_ne_Ob (permOrbitFinset_eq_of_mem h)
    have hz_ne_duv : z ≠ duv := fun h => hz_not_a (h ▸ mem_permOrbitFinset_self _ _)
    have hz_ne_dvu : z ≠ dvu := fun h => hz_not_b (h ▸ mem_permOrbitFinset_self _ _)
    let d : G'.Dart :=
      e.symm ⟨⟨z, hz_ne_duv⟩, fun h => hz_ne_dvu (congrArg Subtype.val h)⟩
    have hlift_d : lift d = z := rfl
    have hφ_eq : permOrbitFinset φmid z = permOrbitFinset (faceNext R) z :=
      permOrbitFinset_mul_swap_of_notMem_both (faceNext R) hz_not_a hz_not_b
    have hduv_not : duv ∉ permOrbitFinset (faceNext R) z := fun h =>
      hz_not_a (permOrbitFinset_symm h)
    have hdvu_not : dvu ∉ permOrbitFinset (faceNext R) z := fun h =>
      hz_not_b (permOrbitFinset_symm h)
    have hO_eq : (permOrbitFinset (faceNext R') d).image lift = permOrbitFinset (faceNext R) z := by
      rw [horb_lift d, hlift_d, hφ_eq, Finset.erase_eq_of_notMem hduv_not,
        Finset.erase_eq_of_notMem hdvu_not]
    have hne_Om : permOrbitFinset (faceNext R') d ≠ Om := by
      intro heq
      have hz_in : z ∈ Om.image lift := by
        rw [← heq, hO_eq]; exact mem_permOrbitFinset_self _ _
      rw [hOm_lift] at hz_in
      have hz_u : z ∈ Oa ∪ Ob :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_in)
      rcases Finset.mem_union.mp hz_u with h | h
      · exact hz_not_a h
      · exact hz_not_b h
    exact ⟨permOrbitFinset (faceNext R') d, ⟨hne_Om, d, rfl⟩, hO_eq⟩

private lemma hamiltonianCycle_edges_subset_and_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : w.IsHamiltonianCycle) :
    w.edges.toFinset ⊆ G.edgeFinset ∧ w.edges.toFinset.card = Fintype.card V :=
  ⟨fun _ he => G.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he)), by
    rw [List.toFinset_card_of_nodup hw.isCycle.edges_nodup, SimpleGraph.Walk.length_edges,
      hw.length_eq]⟩

private lemma grinberg_partition_aux {V : Type u} [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
      (_hconn : G.Connected) (_hplan : eulerGenus R = 0)
      {v₀ : V} {w : G.Walk v₀ v₀} (_hw : w.IsHamiltonianCycle),
      G.edgeFinset.card - Fintype.card V = k →
      ∃ Fin_set Fout_set : Finset (Finset (G.Dart)),
        Disjoint Fin_set Fout_set ∧
        Fin_set ∪ Fout_set = dartFaceSet R ∧
        Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
        (∑ O ∈ Fin_set, (O.card - 2)) = Fintype.card V - 2 ∧
        (∑ O ∈ Fout_set, (O.card - 2)) = Fintype.card V - 2 := by
  intro k
  induction k with
  | zero =>
    intro G _ R hconn hplan v₀ w hw hk0
    have hV3 : 3 ≤ Fintype.card V := hw.length_eq ▸ hw.three_le_length
    have hdeg2_ge : ∀ x : V, 2 ≤ G.degree x := two_le_vertDeg_of_isHamiltonianCycle hw
    have ⟨hwe_sub, hwe_card⟩ := hamiltonianCycle_edges_subset_and_card hw
    have hbasic := rotationSystem_basic_and_bridge_laws G
    have hE_ge : Fintype.card V ≤ G.edgeFinset.card := by
      rw [← hwe_card]
      exact Finset.card_le_card hwe_sub
    have hE_eq : G.edgeFinset.card = Fintype.card V := by omega
    have hdeg2 : ∀ x : V, G.degree x = 2 := by
      have hsum : ∑ x : V, G.degree x = 2 * Fintype.card V := by
        rw [G.sum_degrees_eq_twice_card_edges, hE_eq]
      intro x
      by_contra hne
      have hgt : 2 < G.degree x := lt_of_le_of_ne (hdeg2_ge x) (Ne.symm hne)
      have hlt := Finset.sum_lt_sum (fun y _ => hdeg2_ge y) ⟨x, Finset.mem_univ _, hgt⟩
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
      omega
    have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_pos_degree G fun x => by
      have := hdeg2 x; omega
    have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
    have hF_eq : faceCount R = (dartFaceSet R).card :=
      (hbasic.right.right.right R).right hiso0
    have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
    have hcardF2 : (dartFaceSet R).card = 2 := by omega
    obtain ⟨O₁, O₂, hO12, hDF_eq⟩ := Finset.card_eq_two.mp hcardF2
    have hO_ge_V : ∀ O ∈ dartFaceSet R, Fintype.card V ≤ O.card := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨d₀, -, rfl⟩
      let S : Finset V := (permOrbitFinset (faceNext R) d₀).image fun d => d.fst
      have hS_ne : S.Nonempty := ⟨d₀.fst, Finset.mem_image.mpr
        ⟨d₀, mem_permOrbitFinset_self _ _, rfl⟩⟩
      have hS_closed : ∀ x y : V, G.Adj x y → x ∈ S → y ∈ S := by
        intro x y hxy hxS
        rcases Finset.mem_image.mp hxS with ⟨d, hd_orb, hdx⟩
        by_cases hdy : d.snd = y
        · refine Finset.mem_image.mpr ⟨faceNext R d,
            permOrbitFinset_trans hd_orb ((mem_permOrbitFinset_iff _ d _).mpr ⟨1, rfl⟩), ?_⟩
          change (R.rot (SimpleGraph.Dart.symm d)).fst = y
          rw [R.rot_fst]; exact hdy
        · let d' : G.Dart := ⟨(x, y), hxy⟩
          have hd_ne_d' : d ≠ d' := fun h => hdy (congrArg (fun z : G.Dart => z.snd) h)
          have hrot_d' : R.rot d' = d := by
            have hrot_ne : R.rot d' ≠ d' := rot_ne_self_of_two_le_vertDeg R (hdeg2_ge x)
            have hfst' : (R.rot d').fst = x := R.rot_fst d'
            have h2nbrs : (Finset.univ.filter fun u : V => G.Adj x u) = {d.snd, y} := by
              apply Finset.eq_of_subset_of_card_le
              · intro u hu
                have h2 := hdeg2 x
                rw [degree_eq_card_filter_adj] at h2
                have hsub : ({d.snd, y} : Finset V) ⊆
                    Finset.univ.filter fun w : V => G.Adj x w := by
                  intro w hw
                  rcases Finset.mem_insert.mp hw with rfl | hw
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx ▸ d.adj⟩
                  · rw [Finset.mem_singleton.mp hw]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
                have heq_f := Finset.eq_of_subset_of_card_le hsub (by
                  rw [Finset.card_pair hdy, h2])
                exact heq_f ▸ hu
              · rw [Finset.card_pair hdy, ← degree_eq_card_filter_adj]
                exact le_of_eq (hdeg2 x).symm
            have hmem_r : (R.rot d').snd ∈ ({d.snd, y} : Finset V) := by
              rw [← h2nbrs]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst' ▸ (R.rot d').adj⟩
            rcases Finset.mem_insert.mp hmem_r with hs | hs
            · exact SimpleGraph.Dart.ext _ _ (Prod.ext (hfst'.trans hdx.symm) hs)
            · exact absurd
                (SimpleGraph.Dart.ext _ _ (Prod.ext hfst' (Finset.mem_singleton.mp hs))) hrot_ne
          let d'' : G.Dart := SimpleGraph.Dart.symm d'
          have hfn_d'' : faceNext R d'' = d := by
            change R.rot (SimpleGraph.Dart.symm (SimpleGraph.Dart.symm d')) = d
            have hrev2 : d'.symm.symm = d' := SimpleGraph.Dart.symm_symm d'
            rw [hrev2, hrot_d']
          have hd''_orb : d'' ∈ permOrbitFinset (faceNext R) d₀ :=
            permOrbitFinset_trans hd_orb
              (permOrbitFinset_symm ((mem_permOrbitFinset_iff _ d'' d).mpr ⟨1, hfn_d''⟩))
          exact Finset.mem_image.mpr ⟨d'', hd''_orb, rfl⟩
      have hS_univ : S = Finset.univ := by
        obtain ⟨x₀, hx₀⟩ := hS_ne
        ext y
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨p⟩ := hconn x₀ y
        have hwalk_S : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
          intro a b q
          induction q with
          | nil => exact id
          | cons hab _ ih => intro ha; exact ih (hS_closed _ _ hab ha)
        exact hwalk_S p hx₀
      calc Fintype.card V = S.card := by rw [hS_univ, Finset.card_univ]
        _ ≤ (permOrbitFinset (faceNext R) d₀).card := Finset.card_image_le
    have hO1_ge : Fintype.card V ≤ O₁.card :=
      hO_ge_V O₁ (hDF_eq ▸ Finset.mem_insert_self _ _)
    have hO2_ge : Fintype.card V ≤ O₂.card :=
      hO_ge_V O₂ (hDF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsum_O : O₁.card + O₂.card = 2 * Fintype.card V := by
      have h1 := (hbasic.right.right.right R).left
      rw [hDF_eq, Finset.sum_pair hO12, hE_eq] at h1
      exact h1
    have hO1_eq : O₁.card = Fintype.card V := by omega
    have hO2_eq : O₂.card = Fintype.card V := by omega
    refine ⟨{O₁}, {O₂}, Finset.disjoint_singleton.mpr hO12, ?_,
      Finset.singleton_nonempty O₁, Finset.singleton_nonempty O₂, ?_, ?_⟩
    · rw [Finset.singleton_union, hDF_eq]
    · rw [Finset.sum_singleton, hO1_eq]
    · rw [Finset.sum_singleton, hO2_eq]
  | succ k ih =>
    intro G _ R hconn hplan v₀ w hw hk
    have hV3 : 3 ≤ Fintype.card V := hw.length_eq ▸ hw.three_le_length
    have ⟨hwe_sub, hwe_card⟩ := hamiltonianCycle_edges_subset_and_card hw
    have hbasic := rotationSystem_basic_and_bridge_laws G
    have hlt_card : w.edges.toFinset.card < G.edgeFinset.card := by
      rw [hwe_card]; omega
    have hsdiff_ne : (G.edgeFinset \ w.edges.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hwe_sub]; omega
    obtain ⟨e, he_sdiff⟩ := hsdiff_ne
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_G, he_not_w⟩
    revert he_G he_not_w
    refine Sym2.ind (fun u v huv_mem hnotw_mem => ?_) e
    have huv : G.Adj u v := G.mem_edgeFinset.mp huv_mem
    have hnotw : s(u, v) ∉ w.edges := fun h => hnotw_mem (List.mem_toFinset.mpr h)
    let G' := (G.deleteEdges {s(u, v)})
    let R' := deleteEdgeRot R huv
    have hw_edges_G' : ∀ e' : Sym2 V, e' ∈ w.edges → e' ∈ G'.edgeSet := by
      intro e' he'
      have hG : e' ∈ G.edgeSet := w.edges_subset_edgeSet he'
      have hne : e' ≠ s(u, v) := fun h => hnotw (h ▸ he')
      revert hG hne
      refine Sym2.ind (fun x y hxy hne => deleteEdge_adj_iff.mpr ⟨hxy, fun h => hne ?_⟩) e'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    let w' : G'.Walk v₀ v₀ := w.transfer G' hw_edges_G'
    have hw' : w'.IsHamiltonianCycle := hw.transfer hw_edges_G'
    have hconn' : G'.Connected := hw'.connected
    have hdel_laws := (euler_poincare_and_deleteEdge_laws R).right.right.right.left huv
    have hE' : G'.edgeFinset.card + 1 = G.edgeFinset.card := hdel_laws.left
    have hplan' : eulerGenus R' = 0 := by
      have hle : eulerGenus R' ≤ eulerGenus R := hdel_laws.right.left
      omega
    have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
    have hcomp1' : graphCompCount G' = 1 :=
      (rotationSystem_basic_and_bridge_laws G').right.left.mpr hconn'
    have hdiff : (⟨(v, u), huv.symm⟩ : G.Dart) ∉
        permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ := by
      intro hsame
      have hfc : faceCount R' = faceCount R + 1 := (faceCount_deleteEdgeRot_cases R huv).right hsame
      have heul := (euler_poincare_and_deleteEdge_laws R).right.right.left
      have heul' : Fintype.card V + faceCount R' + 2 * eulerGenus R' =
          G'.edgeFinset.card + 2 * graphCompCount G' :=
        (euler_poincare_and_deleteEdge_laws R').right.right.left
      omega
    have hrot_u : R.rot ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩ :=
      rot_ne_self_of_two_le_vertDeg R (two_le_vertDeg_of_isHamiltonianCycle hw u)
    obtain ⟨Fin', Fout', hdisj', hunion', hne_in', hne_out', hsum_in', hsum_out'⟩ :=
      ih R' hconn' hplan' hw' (by omega)
    let lift : G'.Dart → G.Dart := fun d => ⟨d.toProd, (deleteEdge_adj_iff.mp d.adj).left⟩
    have hlift_inj : Function.Injective lift := fun _ _ h =>
      SimpleGraph.Dart.ext _ _ (congrArg (fun d : G.Dart => d.toProd) h)
    have hflift_inj : Function.Injective (Finset.image lift) := Finset.image_injective hlift_inj
    let Oa := permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    let Ob := permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩
    obtain ⟨Om, hOm_mem, hOa_mem, hOb_mem, hOa_ne_Ob, hOm_card, hbij⟩ :=
      dartFaceSet_deleteEdgeRot_of_diff_face R huv hdiff hrot_u
    have hOa_ge3 : 3 ≤ Oa.card := three_le_face_card_of_connected R hconn hV3 Oa hOa_mem
    have hOb_ge3 : 3 ≤ Ob.card := three_le_face_card_of_connected R hconn hV3 Ob hOb_mem
    have hOm_card' : Om.card + 2 = Oa.card + Ob.card := hOm_card
    have hsplit_card : Om.card - 2 = (Oa.card - 2) + (Ob.card - 2) := by omega
    have hstep_lift : ∀ A B : Finset (Finset (G'.Dart)),
        Disjoint A B → A ∪ B = dartFaceSet R' → B.Nonempty → Om ∈ A →
        (∑ O' ∈ A, (O'.card - 2)) = Fintype.card V - 2 →
        (∑ O' ∈ B, (O'.card - 2)) = Fintype.card V - 2 →
        ∃ A_new B_new : Finset (Finset (G.Dart)),
          Disjoint A_new B_new ∧ A_new ∪ B_new = dartFaceSet R ∧
          A_new.Nonempty ∧ B_new.Nonempty ∧
          (∑ O ∈ A_new, (O.card - 2)) = Fintype.card V - 2 ∧
          (∑ O ∈ B_new, (O.card - 2)) = Fintype.card V - 2 := by
      intro A B hdisjAB hunionAB hneB hOmA hsumA hsumB
      have hOm_notB : Om ∉ B := Finset.disjoint_left.mp hdisjAB hOmA
      have hAe_sub : A.erase Om ⊆ (dartFaceSet R').erase Om := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
        exact Finset.mem_erase.mpr ⟨hne, hunionAB ▸ Finset.mem_union_left _ hxA⟩
      have hB_sub : B ⊆ (dartFaceSet R').erase Om := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hOm_notB (h ▸ hx),
          hunionAB ▸ Finset.mem_union_right _ hx⟩
      have hAimg_sub : (A.erase Om).image (Finset.image lift) ⊆
          ((dartFaceSet R).erase Oa).erase Ob :=
        hbij ▸ Finset.image_subset_image hAe_sub
      have hBimg_sub : B.image (Finset.image lift) ⊆ ((dartFaceSet R).erase Oa).erase Ob :=
        hbij ▸ Finset.image_subset_image hB_sub
      have hOa_notA : Oa ∉ (A.erase Om).image (Finset.image lift) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hAimg_sub h)).right).left rfl
      have hOb_notA : Ob ∉ (A.erase Om).image (Finset.image lift) := fun h =>
        (Finset.mem_erase.mp (hAimg_sub h)).left rfl
      have hOa_notB : Oa ∉ B.image (Finset.image lift) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hBimg_sub h)).right).left rfl
      have hOb_notB : Ob ∉ B.image (Finset.image lift) := fun h =>
        (Finset.mem_erase.mp (hBimg_sub h)).left rfl
      let A_new := insert Oa (insert Ob ((A.erase Om).image (Finset.image lift)))
      let B_new := B.image (Finset.image lift)
      have hdisj_img : Disjoint ((A.erase Om).image (Finset.image lift)) B_new := by
        rw [Finset.disjoint_left]
        intro O hOA hOB
        rcases Finset.mem_image.mp hOA with ⟨O₁, hO₁, rfl⟩
        rcases Finset.mem_image.mp hOB with ⟨O₂, hO₂, heq⟩
        exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase hO₁)
          ((hflift_inj heq) ▸ hO₂)
      have hdisj_new : Disjoint A_new B_new := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        exact ⟨hOa_notB, hOb_notB, hdisj_img⟩
      have hunion_new : A_new ∪ B_new = dartFaceSet R := by
        have h1 : (A.erase Om) ∪ B = (dartFaceSet R').erase Om := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, ← hunionAB]
          constructor
          · rintro (⟨hne, hA⟩ | hB)
            · exact ⟨hne, Or.inl hA⟩
            · exact ⟨fun h => hOm_notB (h ▸ hB), Or.inr hB⟩
          · rintro ⟨hne, hA | hB⟩
            · exact Or.inl ⟨hne, hA⟩
            · exact Or.inr hB
        have h2 : ((A.erase Om).image (Finset.image lift)) ∪ B_new =
            ((dartFaceSet R).erase Oa).erase Ob := by
          rw [← Finset.image_union, h1, hbij]
        ext O
        simp only [A_new, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | rfl | hA) | hB)
          · exact hOa_mem
          · exact hOb_mem
          · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
              h2 ▸ Finset.mem_union_left _ hA
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
          · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
              h2 ▸ Finset.mem_union_right _ hB
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
        · intro hO
          by_cases h1a : O = Oa
          · exact Or.inl (Or.inl h1a)
          · by_cases h1b : O = Ob
            · exact Or.inl (Or.inr (Or.inl h1b))
            · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
                Finset.mem_erase.mpr ⟨h1b, Finset.mem_erase.mpr ⟨h1a, hO⟩⟩
              rw [← h2, Finset.mem_union] at hmem
              rcases hmem with hA | hB
              · exact Or.inl (Or.inr (Or.inr hA))
              · exact Or.inr hB
      have hsumB_new : (∑ O ∈ B_new, (O.card - 2)) = Fintype.card V - 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hflift_inj h)]
        rw [Finset.sum_congr rfl fun O' _ => by
          rw [Finset.card_image_of_injective O' hlift_inj]]
        exact hsumB
      have hsumA_new : (∑ O ∈ A_new, (O.card - 2)) = Fintype.card V - 2 := by
        have hOa_not_ins : Oa ∉ insert Ob ((A.erase Om).image (Finset.image lift)) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hOa_ne_Ob, hOa_notA⟩
        rw [Finset.sum_insert hOa_not_ins, Finset.sum_insert hOb_notA,
          Finset.sum_image (fun _ _ _ _ h => hflift_inj h),
          Finset.sum_congr rfl fun O' _ => by rw [Finset.card_image_of_injective O' hlift_inj]]
        have hadd := Finset.add_sum_erase A (fun O' => O'.card - 2) hOmA
        omega
      exact ⟨A_new, B_new, hdisj_new, hunion_new, ⟨Oa, Finset.mem_insert_self _ _⟩,
        hneB.image _, hsumA_new, hsumB_new⟩
    have hOm_u : Om ∈ Fin' ∪ Fout' := hunion'.symm ▸ hOm_mem
    rcases Finset.mem_union.mp hOm_u with hOm_in | hOm_out
    · exact hstep_lift Fin' Fout' hdisj' hunion' hne_out' hOm_in hsum_in' hsum_out'
    · obtain ⟨B_new, A_new, hdisj_ba, hunion_ba, hne_b, hne_a, hsum_b, hsum_a⟩ :=
        hstep_lift Fout' Fin' hdisj'.symm (Finset.union_comm Fout' Fin' ▸ hunion') hne_in'
          hOm_out hsum_out' hsum_in'
      exact ⟨A_new, B_new, hdisj_ba.symm, Finset.union_comm A_new B_new ▸ hunion_ba,
        hne_a, hne_b, hsum_a, hsum_b⟩

/-- E. J. Grinberg's (1968) planar Hamiltonian face-partition identity: every Hamiltonian cycle in
a connected finite simple planar map partitions `dartFaceSet R` into two nonempty disjoint face
families `Fin_set, Fout_set` satisfying `∑ O ∈ Fin_set, (O.card - 2) = V - 2`,
`∑ O ∈ Fout_set, (O.card - 2) = V - 2`, and the signed degree-weighted balance equation
`∑ k, (k - 2) * (f'_k - f''_k) = 0`. -/
theorem grinberg_hamiltonian_face_identity {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (hconn : G.Connected) (hplan : eulerGenus R = 0)
    {v₀ : V} {w : G.Walk v₀ v₀} (hw : w.IsHamiltonianCycle) :
    ∃ Fin_set Fout_set : Finset (Finset (G.Dart)),
      Disjoint Fin_set Fout_set ∧
      Fin_set ∪ Fout_set = dartFaceSet R ∧
      Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
      (∑ O ∈ Fin_set, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ O ∈ Fout_set, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ k ∈ (dartFaceSet R).image Finset.card,
        ((k : ℤ) - 2) *
          (((Fin_set.filter fun O => O.card = k).card : ℤ) -
            ((Fout_set.filter fun O => O.card = k).card : ℤ))) = 0 := by
  obtain ⟨Fin_set, Fout_set, hdisj, hunion, hne_in, hne_out, hsum_in, hsum_out⟩ :=
    grinberg_partition_aux (G.edgeFinset.card - Fintype.card V) R hconn hplan hw rfl
  have hV3 : 3 ≤ Fintype.card V := hw.length_eq ▸ hw.three_le_length
  have hsub_in : Fin_set ⊆ dartFaceSet R := hunion ▸ Finset.subset_union_left
  have hsub_out : Fout_set ⊆ dartFaceSet R := hunion ▸ Finset.subset_union_right
  let K := (dartFaceSet R).image Finset.card
  have hgrp : ∀ A : Finset (Finset (G.Dart)), A ⊆ dartFaceSet R →
      (∑ k ∈ K, ((k : ℤ) - 2) * ((A.filter fun O => O.card = k).card : ℤ)) =
        ((∑ O ∈ A, (O.card - 2) : ℕ) : ℤ) := by
    intro A hA
    have h1 : ∀ k ∈ K, ((k : ℤ) - 2) * ((A.filter fun O => O.card = k).card : ℤ) =
        ∑ O ∈ A.filter (fun O => O.card = k), ((O.card : ℤ) - 2) := by
      intro k _
      rw [Finset.sum_congr rfl fun O hO => by rw [(Finset.mem_filter.mp hO).right],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1,
      Finset.sum_fiberwise_of_maps_to (fun O hO => Finset.mem_image_of_mem _ (hA hO)),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hge3 : 3 ≤ O.card := three_le_face_card_of_connected R hconn hV3 O (hA hO)
    rw [Nat.cast_sub (by omega : 2 ≤ O.card)]
    rfl
  refine ⟨Fin_set, Fout_set, hdisj, hunion, hne_in, hne_out, hsum_in, hsum_out, ?_⟩
  rw [Finset.sum_congr rfl (fun (k : ℕ) _ => mul_sub ((k : ℤ) - 2) _ _), Finset.sum_sub_distrib,
    hgrp Fin_set hsub_in, hgrp Fout_set hsub_out, hsum_in, hsum_out, sub_self]

/-! #### E. J. Grinberg's (1968) `46`-vertex `3`-connected cubic planar non-Hamiltonian graph -/

private def grinbergShift (s : Fin 3) (x : Fin 46) : Fin 46 :=
  if h : x.val < 45 then
    ⟨((x.val / 15 + s.val) % 3) * 15 + x.val % 15, by omega⟩
  else
    ⟨45, by decide⟩

private def grinbergBase15 (r : Fin 15) : List (Fin 46) :=
  match r.val with
  | 0 => [1, 3, 32]
  | 1 => [2, 9, 0]
  | 2 => [15, 20, 1]
  | 3 => [0, 10, 4]
  | 4 => [3, 6, 5]
  | 5 => [32, 4, 8]
  | 6 => [4, 11, 7]
  | 7 => [6, 12, 8]
  | 8 => [5, 7, 39]
  | 9 => [1, 23, 10]
  | 10 => [3, 9, 11]
  | 11 => [6, 10, 13]
  | 12 => [7, 13, 14]
  | 13 => [12, 11, 29]
  | _ => [43, 12, 45]

private def grinberg46Tbl (u : Fin 46) : List (Fin 46) :=
  if h : u.val < 45 then
    (grinbergBase15 ⟨u.val % 15, by omega⟩).map (grinbergShift ⟨u.val / 15, by omega⟩)
  else
    [29, 44, 14]

private def checkCubicTblBool {n : ℕ} (tbl : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun u =>
    match tbl u with
    | [a, b, c] =>
      decide (a ≠ b) && decide (b ≠ c) && decide (a ≠ c) &&
      decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c) &&
      (tbl a).any (fun x => decide (x = u)) &&
      (tbl b).any (fun x => decide (x = u)) &&
      (tbl c).any (fun x => decide (x = u))
    | _ => false

private lemma cubicTbl_props {n : ℕ} (tbl : Fin n → List (Fin n))
    (hchk : checkCubicTblBool tbl = true) :
    (∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v) ∧
    (∀ u : Fin n, u ∉ tbl u) ∧
    (∀ u : Fin n, (tbl u).Nodup) ∧
    (∀ u : Fin n, (tbl u).length = 3) ∧
    (∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) v ∈ tbl u) ∧
    (∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) v ∈ tbl u) ∧
    (∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v) ∧
    (∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v) ∧
    (∀ u v w : Fin n, v ∈ tbl u → w ∈ tbl u →
      ∃ k < 3, (listCyclicNext (tbl u))^[k] v = w) := by
  have hrow : ∀ u : Fin n, ∃ a b c : Fin n,
      tbl u = [a, b, c] ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ∈ tbl a ∧ u ∈ tbl b ∧ u ∈ tbl c := by
    intro u
    have hu := (List.all_eq_true.mp hchk) u (List.mem_finRange u)
    cases htu : tbl u with
    | nil => simp [htu] at hu
    | cons a l1 =>
      cases l1 with
      | nil => simp [htu] at hu
      | cons b l2 =>
        cases l2 with
        | nil => simp [htu] at hu
        | cons c l3 =>
          cases l3 with
          | nil =>
            simp only [htu, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hu
            rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, hua⟩, hub⟩, huc⟩, ⟨_, ha, rfl⟩⟩,
              ⟨_, hb, rfl⟩⟩, ⟨_, hc, rfl⟩⟩
            exact ⟨a, b, c, rfl, hab, hbc, hac, hua, hub, huc, ha, hb, hc⟩
          | cons _ _ => simp [htu] at hu
  have hcyc3 : ∀ {a b c : Fin n}, a ≠ b → b ≠ c → a ≠ c →
      listCyclicNext [a, b, c] a = b ∧ listCyclicNext [a, b, c] b = c ∧
      listCyclicNext [a, b, c] c = a ∧ listCyclicPrev [a, b, c] a = c ∧
      listCyclicPrev [a, b, c] b = a ∧ listCyclicPrev [a, b, c] c = b := by
    intro a b c hab hbc hac
    simp [listCyclicNext, listCyclicPrev, listNextElem, hab, hbc, hac,
      hab.symm, hbc.symm, hac.symm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hv
    obtain ⟨a, b, c, htu, -, -, -, -, -, -, ha, hb, hc⟩ := hrow u
    rw [htu] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro u hu
    obtain ⟨a, b, c, htu, -, -, -, hua, hub, huc, -, -, -⟩ := hrow u
    rw [htu] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hua rfl
    · exact hub rfl
    · exact huc rfl
  · intro u
    obtain ⟨a, b, c, htu, hab, hbc, hac, -, -, -, -, -, -⟩ := hrow u
    rw [htu]; simp [hab, hbc, hac]
  · intro u
    obtain ⟨a, b, c, htu, -⟩ := hrow u
    rw [htu]; rfl
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, -, -, -⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · rw [hna]; exact Or.inr (Or.inl rfl)
    · rw [hnb]; exact Or.inr (Or.inr rfl)
    · rw [hnc]; exact Or.inl rfl
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨-, -, -, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · rw [hpa]; exact Or.inr (Or.inr rfl)
    · rw [hpb]; exact Or.inl rfl
    · rw [hpc]; exact Or.inr (Or.inl rfl)
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hna, hpb]
    · rw [hnb, hpc]
    · rw [hnc, hpa]
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hpa, hnc]
    · rw [hpb, hna]
    · rw [hpc, hnb]
  · intro u v w hv hw
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, -, -, -⟩ := hcyc3 hab hbc hac
    rw [htu] at hv hw ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, hna⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hna, hnb]⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hnb, hnc]⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, hnb⟩
    · exact ⟨1, by decide, hnc⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hnc, hna]⟩
    · exact ⟨0, by decide, rfl⟩

private lemma grinberg46Tbl_valid : checkCubicTblBool grinberg46Tbl = true := by decide

/-- E. J. Grinberg's (1968) `46`-vertex `3`-connected cubic planar non-Hamiltonian graph. -/
def grinberg46Graph : SimpleGraph (Fin 46) where
  Adj u v := v ∈ grinberg46Tbl u
  symm := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).left⟩
  loopless := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).right.left⟩

/-- Computable adjacency decidability for `grinberg46Graph`. -/
@[no_expose] instance instDecidableRelGrinberg46GraphAdj : DecidableRel grinberg46Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ grinberg46Tbl u))

/-- Explicit planar (`eulerGenus = 0`) combinatorial rotation system on `grinberg46Graph` with
`25` faces (`21` pentagons, `3` octagons, and `1` nonagon). -/
def grinberg46Rot : GraphRotationSystem grinberg46Graph :=
  let hp := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  rotOfNext_aux (G := grinberg46Graph) 3
    (fun u v => listCyclicNext (grinberg46Tbl u) v)
    (fun u v => listCyclicPrev (grinberg46Tbl u) v)
    hp.right.right.right.right.left
    hp.right.right.right.right.right.left
    hp.right.right.right.right.right.right.left
    hp.right.right.right.right.right.right.right.left
    hp.right.right.right.right.right.right.right.right

private def grinberg46Faces : List (List (Fin 46)) :=
  [[0, 1, 2, 15, 16, 17, 30, 31, 32],
   [0, 3, 10, 9, 1], [0, 32, 5, 4, 3], [1, 9, 23, 20, 2], [2, 20, 19, 18, 15],
   [3, 4, 6, 11, 10], [4, 5, 8, 7, 6], [5, 32, 31, 39, 8], [6, 7, 12, 13, 11],
   [7, 8, 39, 40, 41, 43, 14, 12], [9, 10, 11, 13, 29, 27, 22, 23],
   [12, 14, 45, 29, 13], [14, 43, 42, 44, 45], [15, 18, 25, 24, 16],
   [16, 24, 38, 35, 17], [17, 35, 34, 33, 30], [18, 19, 21, 26, 25],
   [19, 20, 23, 22, 21], [21, 22, 27, 28, 26], [24, 25, 26, 28, 44, 42, 37, 38],
   [27, 29, 45, 44, 28], [30, 33, 40, 39, 31], [33, 34, 36, 41, 40],
   [34, 35, 38, 37, 36], [36, 37, 42, 43, 41]]

private def grinbergDartFaceIdx (u : Fin 46) : List (Fin 25) :=
  match u.val with
  | 0 => [0, 1, 2] | 1 => [0, 3, 1] | 2 => [0, 4, 3] | 3 => [2, 1, 5] | 4 => [2, 5, 6]
  | 5 => [7, 2, 6] | 6 => [6, 5, 8] | 7 => [6, 8, 9] | 8 => [7, 6, 9] | 9 => [1, 3, 10]
  | 10 => [5, 1, 10] | 11 => [8, 5, 10] | 12 => [9, 8, 11] | 13 => [11, 8, 10]
  | 14 => [12, 9, 11] | 15 => [0, 13, 4] | 16 => [0, 14, 13] | 17 => [0, 15, 14]
  | 18 => [4, 13, 16] | 19 => [4, 16, 17] | 20 => [3, 4, 17] | 21 => [17, 16, 18]
  | 22 => [17, 18, 10] | 23 => [3, 17, 10] | 24 => [13, 14, 19] | 25 => [16, 13, 19]
  | 26 => [18, 16, 19] | 27 => [10, 18, 20] | 28 => [20, 18, 19] | 29 => [11, 10, 20]
  | 30 => [0, 21, 15] | 31 => [0, 7, 21] | 32 => [0, 2, 7] | 33 => [15, 21, 22]
  | 34 => [15, 22, 23] | 35 => [14, 15, 23] | 36 => [23, 22, 24] | 37 => [23, 24, 19]
  | 38 => [14, 23, 19] | 39 => [21, 7, 9] | 40 => [22, 21, 9] | 41 => [24, 22, 9]
  | 42 => [19, 24, 12] | 43 => [12, 24, 9] | 44 => [20, 19, 12] | _ => [11, 20, 12]

private def checkGrinbergFacesValidBool : Bool :=
  let facePair : Fin 46 × Fin 46 → Fin 46 × Fin 46 :=
    fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)
  grinberg46Faces.all fun c =>
    validFaceCycleBool facePair c &&
    (cyclePairs c).all (fun pr => (grinberg46Tbl pr.fst).any fun x => decide (x = pr.snd))

private def matchTripleBool {α : Type*} (l : List α) (p : α → α → α → Bool) : Bool :=
  match l with
  | [a, b, c] => p a b c
  | _ => false

private def checkGrinbergFacesCoverBool : Bool :=
  (List.finRange 46).all fun u =>
    matchTripleBool (grinberg46Tbl u) fun v₀ v₁ v₂ =>
      matchTripleBool (grinbergDartFaceIdx u) fun f₀ f₁ f₂ =>
        (cyclePairs (grinberg46Faces.getD f₀.val [])).any (fun pr => decide (pr = (u, v₀))) &&
        (cyclePairs (grinberg46Faces.getD f₁.val [])).any (fun pr => decide (pr = (u, v₁))) &&
        (cyclePairs (grinberg46Faces.getD f₂.val [])).any (fun pr => decide (pr = (u, v₂)))

private def isValidPathBool (p : List (Fin 46)) : Bool :=
  match p with
  | [] => false
  | _ :: [] => true
  | x :: y :: rest =>
    (grinberg46Tbl x).any (fun z => decide (z = y)) && isValidPathBool (y :: rest)

private def listsDisjointBool (l₁ l₂ : List (Fin 46)) : Bool :=
  l₁.all fun x => l₂.all fun y => decide (x ≠ y)

private def isCoreBool (x : Fin 46) : Bool :=
  decide (x = 0) || decide (x = 15) || decide (x = 30) || decide (x = 45)

private def grinbergPair45_0 : List (List (Fin 46)) :=
  [[45, 29, 13, 11, 10, 3, 0],
   [45, 44, 28, 27, 22, 23, 9, 1, 0],
   [45, 14, 12, 7, 8, 5, 32, 0]]

private def grinbergPair0_15 : List (List (Fin 46)) :=
  [[0, 1, 2, 15],
   [0, 3, 10, 9, 23, 20, 19, 18, 15],
   [0, 32, 31, 30, 17, 16, 15]]

private def grinbergBasePaths (r : Fin 14) : List (List (Fin 46)) :=
  match r.val with
  | 0 => [[1, 2, 15], [1, 9, 23, 22, 27, 29, 45], [1, 0]]
  | 1 => [[2, 15], [2, 20, 23, 22, 27, 29, 45], [2, 1, 0]]
  | 2 => [[3, 0], [3, 10, 9, 1, 2, 15], [3, 4, 5, 32, 31, 30]]
  | 3 => [[4, 3, 0], [4, 6, 11, 13, 29, 45], [4, 5, 32, 31, 30]]
  | 4 => [[5, 32, 0], [5, 4, 6, 11, 13, 29, 45], [5, 8, 39, 31, 30]]
  | 5 => [[6, 4, 3, 0], [6, 11, 13, 29, 45], [6, 7, 8, 39, 31, 30]]
  | 6 => [[7, 6, 4, 3, 0], [7, 12, 14, 45], [7, 8, 39, 31, 30]]
  | 7 => [[8, 5, 32, 0], [8, 7, 12, 14, 45], [8, 39, 31, 30]]
  | 8 => [[9, 1, 0], [9, 23, 20, 2, 15], [9, 10, 11, 13, 29, 45]]
  | 9 => [[10, 3, 0], [10, 9, 1, 2, 15], [10, 11, 13, 29, 45]]
  | 10 => [[11, 6, 4, 5, 32, 31, 30], [11, 10, 3, 0], [11, 13, 29, 45]]
  | 11 => [[12, 7, 8, 39, 31, 30], [12, 13, 11, 6, 4, 3, 0], [12, 14, 45]]
  | 12 => [[13, 12, 7, 8, 39, 31, 30], [13, 11, 10, 3, 0], [13, 29, 45]]
  | _ => [[14, 43, 41, 40, 33, 30], [14, 12, 7, 6, 4, 3, 0], [14, 45]]

private def checkPairTripleBool (src dst : Fin 46) (ps : List (List (Fin 46))) : Bool :=
  matchTripleBool ps fun p₁ p₂ p₃ =>
    isValidPathBool p₁ && isValidPathBool p₂ && isValidPathBool p₃ &&
    decide (p₁.head? = some src) && decide (p₁.getLast? = some dst) &&
    decide (p₂.head? = some src) && decide (p₂.getLast? = some dst) &&
    decide (p₃.head? = some src) && decide (p₃.getLast? = some dst) &&
    listsDisjointBool p₁.tail.dropLast p₂.tail.dropLast &&
    listsDisjointBool p₁.tail.dropLast p₃.tail.dropLast &&
    listsDisjointBool p₂.tail.dropLast p₃.tail.dropLast

private def checkBasePathsBool : Bool :=
  (List.finRange 14).all fun r =>
    matchTripleBool (grinbergBasePaths r) fun p₁ p₂ p₃ =>
      let u : Fin 46 := ⟨r.val + 1, by omega⟩
      isValidPathBool p₁ && isValidPathBool p₂ && isValidPathBool p₃ &&
      decide (p₁.head? = some u) && decide (p₂.head? = some u) && decide (p₃.head? = some u) &&
      (match p₁.getLast?, p₂.getLast?, p₃.getLast? with
       | some x₁, some x₂, some x₃ =>
         isCoreBool x₁ && isCoreBool x₂ && isCoreBool x₃
       | _, _, _ => false) &&
      listsDisjointBool p₁.tail p₂.tail &&
      listsDisjointBool p₁.tail p₃.tail &&
      listsDisjointBool p₂.tail p₃.tail

private def checkShiftAutomBool : Bool :=
  (List.finRange 3).all fun s =>
    (List.finRange 46).all fun u =>
      (grinberg46Tbl u).all fun v =>
        (grinberg46Tbl (grinbergShift s u)).any fun w => decide (w = grinbergShift s v)

private lemma grinbergShift_adj (s : Fin 3) {u v : Fin 46} (h : grinberg46Graph.Adj u v) :
    grinberg46Graph.Adj (grinbergShift s u) (grinbergShift s v) := by
  have hchk : checkShiftAutomBool = true := by decide
  simp only [checkShiftAutomBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨w, hw, heq⟩ := hchk s (List.mem_finRange s) u (List.mem_finRange u) v h
  exact heq ▸ hw

private lemma grinbergShift_left_inv (s : Fin 3) (x : Fin 46) :
    grinbergShift ⟨(3 - s.val) % 3, by omega⟩ (grinbergShift s x) = x := by
  have h : (List.finRange 3).all (fun s => (List.finRange 46).all (fun x =>
      decide (grinbergShift ⟨(3 - s.val) % 3, by omega⟩ (grinbergShift s x) = x))) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s (List.mem_finRange s) x (List.mem_finRange x)

private lemma grinbergShift_injective (s : Fin 3) : Function.Injective (grinbergShift s) := by
  intro x y hxy
  rw [← grinbergShift_left_inv s x, ← grinbergShift_left_inv s y, hxy]

private lemma isValidPathBool_map_shift (s : Fin 3) {p : List (Fin 46)}
    (hp : isValidPathBool p = true) : isValidPathBool (p.map (grinbergShift s)) = true := by
  induction p with
  | nil => simp [isValidPathBool] at hp
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨z, hz, hzy⟩ := hp.left
      have hadj : grinberg46Graph.Adj (grinbergShift s x) (grinbergShift s y) :=
        grinbergShift_adj s (hzy ▸ hz)
      simp only [List.map_cons, isValidPathBool, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨grinbergShift s y, hadj, rfl⟩, ih hp.right⟩

private lemma reachable_induce_of_validPath {a b : Fin 46} :
    ∀ (p : List (Fin 46)) {u v : Fin 46},
      isValidPathBool p = true →
      (hhd : p.head? = some u) → (hlt : p.getLast? = some v) →
      (hall : ∀ z ∈ p, z ≠ a ∧ z ≠ b) →
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, hall u (List.mem_of_head? hhd)⟩
        ⟨v, hall v (List.mem_of_getLast? hlt)⟩ := by
  intro p
  induction p with
  | nil => intro u v hp; simp [isValidPathBool] at hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro u v _ hhd hlt hall
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hhd; subst hlt
      exact SimpleGraph.Reachable.refl _
    | cons y rest' =>
      intro u v hp hhd hlt hall
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨z, hz, hzy⟩ := hp.left
      have hy_av : y ≠ a ∧ y ≠ b := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hx_av : x ≠ a ∧ x ≠ b := hall x List.mem_cons_self
      have hstep : (grinberg46Graph.induce {w : Fin 46 | w ≠ a ∧ w ≠ b}).Adj
          ⟨x, hx_av⟩ ⟨y, hy_av⟩ := hzy ▸ hz
      have hrest := ih (u := y) (v := v) hp.right rfl
        (by simpa [List.getLast?_cons_cons] using hlt)
        (fun w hw => hall w (List.mem_cons_of_mem _ hw))
      exact hstep.reachable.trans hrest

private lemma mem_interior_of_mem_ne_ends {α : Type*} {p : List α} {u v z : α}
    (hhd : p.head? = some u) (hlt : p.getLast? = some v) (hz : z ∈ p)
    (hzu : z ≠ u) (hzv : z ≠ v) : z ∈ p.tail.dropLast := by
  cases p with
  | nil => cases hhd
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hz_rest : z ∈ rest := by
      rcases List.mem_cons.mp hz with rfl | hr
      · exact absurd rfl hzu
      · exact hr
    cases rest with
    | nil => cases hz_rest
    | cons b rest' =>
      have hlt' : (b :: rest').getLast? = some v := by simpa [List.getLast?_cons_cons] using hlt
      exact List.mem_dropLast_of_mem_of_ne_getLast? hz_rest (by simpa [hlt'] using hzv)

private lemma exists_triple_of_match {α : Type*} {l : List α} {p : α → α → α → Bool}
    (h : matchTripleBool l p = true) :
    ∃ a b c, l = [a, b, c] ∧ p a b c = true := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · exact ⟨a, b, c, rfl, h⟩
  · cases h

private lemma disjoint_map_grinbergShift (s : Fin 3) {l₁ l₂ : List (Fin 46)}
    (hd : listsDisjointBool l₁ l₂ = true) :
    ∀ z, z ∈ l₁.map (grinbergShift s) → z ∉ l₂.map (grinbergShift s) := by
  intro z hz1 hz2
  simp only [listsDisjointBool, List.all_eq_true, decide_eq_true_eq] at hd
  rcases List.mem_map.mp hz1 with ⟨x₁, hx₁, rfl⟩
  rcases List.mem_map.mp hz2 with ⟨x₂, hx₂, heq⟩
  exact hd x₁ hx₁ x₂ hx₂ (grinbergShift_injective s heq).symm

private lemma exists_avoiding_of_three_disjoint {α : Type*} {l₁ l₂ l₃ : List α} (a b : α)
    (h12 : ∀ z, z ∈ l₁ → z ∉ l₂) (h13 : ∀ z, z ∈ l₁ → z ∉ l₃)
    (h23 : ∀ z, z ∈ l₂ → z ∉ l₃) :
    (a ∉ l₁ ∧ b ∉ l₁) ∨ (a ∉ l₂ ∧ b ∉ l₂) ∨ (a ∉ l₃ ∧ b ∉ l₃) := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  by_cases ha1 : a ∈ l₁
  · have hb2 : b ∈ l₂ := h2 (h12 a ha1)
    exact h13 a ha1 (by_contra fun hna3 => h23 b hb2 (h3 hna3))
  · have hb1 : b ∈ l₁ := h1 ha1
    by_cases ha2 : a ∈ l₂
    · exact h23 a ha2 (by_contra fun hna3 => h13 b hb1 (h3 hna3))
    · exact h12 b hb1 (h2 ha2)

private lemma grinberg46_threeConnected (a b u v : Fin 46)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
      ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩ := by
  have hchk45 : checkPairTripleBool 45 0 grinbergPair45_0 = true := by decide
  have hchk015 : checkPairTripleBool 0 15 grinbergPair0_15 = true := by decide
  have hchkBase : checkBasePathsBool = true := by decide
  have hpair_reach : ∀ (s : Fin 3) (src dst : Fin 46) (ps : List (List (Fin 46))),
      checkPairTripleBool src dst ps = true →
      ∀ (hsa : grinbergShift s src ≠ a) (hsb : grinbergShift s src ≠ b)
        (hda : grinbergShift s dst ≠ a) (hdb : grinbergShift s dst ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨grinbergShift s src, ⟨hsa, hsb⟩⟩ ⟨grinbergShift s dst, ⟨hda, hdb⟩⟩ := by
    intro s src dst ps hchk hsa hsb hda hdb
    dsimp only [checkPairTripleBool] at hchk
    obtain ⟨p₁, p₂, p₃, -, hchk⟩ := exists_triple_of_match hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpv1, hpv2⟩, hpv3⟩, hph1⟩, hpl1⟩, hph2⟩, hpl2⟩,
      hph3⟩, hpl3⟩, hpd12⟩, hpd13⟩, hpd23⟩
    have hmap : ∀ l : List (Fin 46), (l.map (grinbergShift s)).tail.dropLast =
        (l.tail.dropLast).map (grinbergShift s) := fun l => by
      rw [← List.map_tail, ← List.map_dropLast]
    have hstep : ∀ (p : List (Fin 46)), isValidPathBool p = true →
        p.head? = some src → p.getLast? = some dst →
        a ∉ (p.tail.dropLast).map (grinbergShift s) ∧ b ∉ (p.tail.dropLast).map (grinbergShift s) →
        (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
          ⟨grinbergShift s src, ⟨hsa, hsb⟩⟩ ⟨grinbergShift s dst, ⟨hda, hdb⟩⟩ := by
      intro p hpv hph hpl ⟨hna, hnb⟩
      have hhq : (p.map (grinbergShift s)).head? = some (grinbergShift s src) := by
        simp [List.head?_map, hph]
      have hlq : (p.map (grinbergShift s)).getLast? = some (grinbergShift s dst) := by
        simp [List.getLast?_map, hpl]
      exact reachable_induce_of_validPath (p.map (grinbergShift s))
        (isValidPathBool_map_shift s hpv) hhq hlq fun z hz =>
          ⟨fun hza => hna (by
            rw [← hmap]; exact mem_interior_of_mem_ne_ends hhq hlq (hza ▸ hz) hsa.symm hda.symm),
           fun hzb => hnb (by
            rw [← hmap]; exact mem_interior_of_mem_ne_ends hhq hlq (hzb ▸ hz) hsb.symm hdb.symm)⟩
    rcases exists_avoiding_of_three_disjoint a b (disjoint_map_grinbergShift s hpd12)
        (disjoint_map_grinbergShift s hpd13) (disjoint_map_grinbergShift s hpd23)
        with h1 | h2 | h3
    · exact hstep p₁ hpv1 hph1 hpl1 h1
    · exact hstep p₂ hpv2 hph2 hpl2 h2
    · exact hstep p₃ hpv3 hph3 hpl3 h3
  have hcore_reach : ∀ (x y : Fin 46), isCoreBool x = true → isCoreBool y = true →
      ∀ (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b),
      (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
        ⟨x, ⟨hxa, hxb⟩⟩ ⟨y, ⟨hya, hyb⟩⟩ := by
    intro x y hx hy hxa hxb hya hyb
    simp only [isCoreBool, Bool.or_eq_true, decide_eq_true_eq] at hx hy
    rcases hx with ((rfl | rfl) | rfl) | rfl <;> rcases hy with ((rfl | rfl) | rfl) | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hpair_reach 0 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 2 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact (hpair_reach 0 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact (hpair_reach 0 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact SimpleGraph.Reachable.refl _
    · exact hpair_reach 1 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 1 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact hpair_reach 2 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 1 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact SimpleGraph.Reachable.refl _
    · exact (hpair_reach 2 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact hpair_reach 0 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact hpair_reach 1 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact hpair_reach 2 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact SimpleGraph.Reachable.refl _
  have hshift_core : ∀ (s : Fin 3) (x : Fin 46),
      isCoreBool x = true → isCoreBool (grinbergShift s x) = true := by decide
  have hto_core : ∀ (w : Fin 46) (hwa : w ≠ a) (hwb : w ≠ b),
      ∃ x : Fin 46, isCoreBool x = true ∧ ∃ (hxa : x ≠ a) (hxb : x ≠ b),
        (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
          ⟨w, ⟨hwa, hwb⟩⟩ ⟨x, ⟨hxa, hxb⟩⟩ := by
    intro w hwa hwb
    by_cases hwc : isCoreBool w = true
    · exact ⟨w, hwc, hwa, hwb, SimpleGraph.Reachable.refl _⟩
    · have hw_lt : w.val < 45 := by
        by_contra hge
        have hw45 : w = 45 := Fin.ext (by omega)
        exact hwc (by simp [hw45, isCoreBool])
      have hw_mod : w.val % 15 ≠ 0 := by
        intro hm0
        have hw_c : w = 0 ∨ w = 15 ∨ w = 30 := by
          rcases (by omega : w.val = 0 ∨ w.val = 15 ∨ w.val = 30) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hw_c with rfl | rfl | rfl <;> exact hwc (by decide)
      let s : Fin 3 := ⟨w.val / 15, by omega⟩
      let r : Fin 14 := ⟨w.val % 15 - 1, by omega⟩
      have hsw : grinbergShift s ⟨r.val + 1, by omega⟩ = w := by
        apply Fin.ext
        simp only [grinbergShift, s, r, dite_eq_left (show r.val + 1 < 45 by omega)]
        have hdiv0 : (w.val % 15 - 1 + 1) / 15 = 0 :=
          Nat.div_eq_of_lt (show w.val % 15 - 1 + 1 < 15 by omega)
        have hmod : (w.val % 15 - 1 + 1) % 15 = w.val % 15 := by
          rw [Nat.sub_add_cancel (by omega)]
          exact Nat.mod_eq_of_lt (show w.val % 15 < 15 by omega)
        have hs3 : (0 + w.val / 15) % 3 = w.val / 15 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hdiv0, hmod, hs3]
        omega
      have hr_chk := (List.all_eq_true.mp hchkBase) r (List.mem_finRange r)
      dsimp only at hr_chk
      obtain ⟨p₁, p₂, p₃, -, hr_chk⟩ := exists_triple_of_match hr_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_chk
      cases hx1 : p₁.getLast? with
      | none => simp [hx1] at hr_chk
      | some x₁ =>
        cases hx2 : p₂.getLast? with
        | none => simp [hx1, hx2] at hr_chk
        | some x₂ =>
          cases hx3 : p₃.getLast? with
          | none => simp [hx1, hx2, hx3] at hr_chk
          | some x₃ =>
            simp only [hx1, hx2, hx3, Bool.and_eq_true] at hr_chk
            rcases hr_chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrv1, hrv2⟩, hrv3⟩, hrh1⟩, hrh2⟩, hrh3⟩,
              ⟨⟨hc1, hc2⟩, hc3⟩⟩, hrd12⟩, hrd13⟩, hrd23⟩
            have hstep : ∀ (p : List (Fin 46)) (x : Fin 46),
                isValidPathBool p = true → p.head? = some ⟨r.val + 1, by omega⟩ →
                p.getLast? = some x → isCoreBool x = true →
                a ∉ p.tail.map (grinbergShift s) ∧ b ∉ p.tail.map (grinbergShift s) →
                ∃ x' : Fin 46, isCoreBool x' = true ∧ ∃ (hxa : x' ≠ a) (hxb : x' ≠ b),
                  (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
                    ⟨w, ⟨hwa, hwb⟩⟩ ⟨x', ⟨hxa, hxb⟩⟩ := by
              intro p x hpv hph hpl hcx ⟨hna, hnb⟩
              let q := p.map (grinbergShift s)
              have hhq : q.head? = some w := by simp [q, List.head?_map, hph, hsw]
              have hlq : q.getLast? = some (grinbergShift s x) := by
                simp [q, List.getLast?_map, hpl]
              have hall : ∀ z ∈ q, z ≠ a ∧ z ≠ b := by
                intro z hz
                cases hq : q with
                | nil => rw [hq] at hhq; cases hhq
                | cons hd tl =>
                  rw [hq] at hhq hz
                  simp only [List.head?_cons, Option.some.injEq] at hhq
                  subst hhq
                  have htl_eq : tl = p.tail.map (grinbergShift s) := by
                    rw [List.map_tail]; change tl = q.tail; rw [hq]; rfl
                  rcases List.mem_cons.mp hz with rfl | htl
                  · exact ⟨hwa, hwb⟩
                  · exact ⟨fun h => hna (htl_eq ▸ h ▸ htl), fun h => hnb (htl_eq ▸ h ▸ htl)⟩
              have hx_av := hall _ (List.mem_of_getLast? hlq)
              exact ⟨grinbergShift s x, hshift_core s x hcx, hx_av.left, hx_av.right,
                reachable_induce_of_validPath q (isValidPathBool_map_shift s hpv) hhq hlq hall⟩
            rcases exists_avoiding_of_three_disjoint a b (disjoint_map_grinbergShift s hrd12)
                (disjoint_map_grinbergShift s hrd13) (disjoint_map_grinbergShift s hrd23)
                with h1 | h2 | h3
            · exact hstep p₁ x₁ hrv1 hrh1 hx1 hc1 h1
            · exact hstep p₂ x₂ hrv2 hrh2 hx2 hc2 h2
            · exact hstep p₃ x₃ hrv3 hrh3 hx3 hc3 h3
  obtain ⟨x, hxc, hxa, hxb, hux⟩ := hto_core u hua hub
  obtain ⟨y, hyc, hya, hyb, hvy⟩ := hto_core v hva hvb
  exact (hux.trans (hcore_reach x y hxc hyc hxa hxb hya hyb)).trans hvy.symm

/-- E. J. Grinberg's (1968) `46`-vertex graph is connected, `3`-connected, cubic (`degree = 3`),
has `69` edges, is planar (`eulerGenus = 0`) with `25` faces (`21` pentagons, `3` octagons,
`1` nonagon), is `5`-colorable (via `heawood_planar_five_colorable`), and is NOT Hamiltonian
(via `grinberg_hamiltonian_face_identity` modulo `3`). -/
theorem grinberg46_cubic_threeConnected_planar_not_hamiltonian :
    grinberg46Graph.Connected ∧
    (∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩) ∧
    (∀ v : Fin 46, grinberg46Graph.degree v = 3) ∧
    grinberg46Graph.edgeFinset.card = 69 ∧
    eulerGenus grinberg46Rot = 0 ∧
    faceCount grinberg46Rot = 25 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 ∧
    grinberg46Graph.Colorable 5 ∧
    ¬ grinberg46Graph.IsHamiltonian := by
  have h3conn : ∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩ :=
    fun a b u v _ hua hub hva hvb => grinberg46_threeConnected a b u v hua hub hva hvb
  have hconn : grinberg46Graph.Connected := by
    refine ⟨fun u v => ?_⟩
    have hex : ∃ a b : Fin 46, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
      have hlt : ({u, v} : Finset (Fin 46)).card < (Finset.univ : Finset (Fin 46)).card := by
        have h1 : ({u, v} : Finset (Fin 46)).card ≤ 2 := Finset.card_le_two
        have h2 : (Finset.univ : Finset (Fin 46)).card = 46 :=
          Finset.card_univ.trans (Fintype.card_fin 46)
        omega
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, a, Ne.symm ha.left, Ne.symm ha.left, Ne.symm ha.right, Ne.symm ha.right⟩
    obtain ⟨a, b, hua, hub, hva, hvb⟩ := hex
    obtain ⟨w⟩ := grinberg46_threeConnected a b u v hua hub hva hvb
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  have htbl := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  have hdeg : ∀ v : Fin 46, grinberg46Graph.degree v = 3 := fun v => by
    rw [degree_eq_card_filter_adj]
    have hf : (Finset.univ.filter fun w : Fin 46 => grinberg46Graph.Adj v w) =
        (grinberg46Tbl v).toFinset := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]; rfl
    rw [hf, List.toFinset_card_of_nodup (htbl.right.right.left v), htbl.right.right.right.left v]
  have hcardD : Fintype.card (grinberg46Graph.Dart) = 138 := by
    rw [SimpleGraph.dart_card_eq_sum_degrees]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hE69 : grinberg46Graph.edgeFinset.card = 69 := by
    have h2E := grinberg46Graph.dart_card_eq_sum_degrees.trans
      grinberg46Graph.sum_degrees_eq_twice_card_edges
    omega
  have hchkV : checkGrinbergFacesValidBool = true := by decide
  simp only [checkGrinbergFacesValidBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hchkV
  have hvalid : ∀ c ∈ grinberg46Faces,
      validFaceCycleBool (fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)) c =
        true := fun c hc => (hchkV c hc).left
  have hadj : ∀ c ∈ grinberg46Faces, ∀ pr ∈ cyclePairs c, grinberg46Graph.Adj pr.fst pr.snd := by
    intro c hc pr hpr
    obtain ⟨x, hx, rfl⟩ := (hchkV c hc).right pr hpr
    exact hx
  have hchkC : checkGrinbergFacesCoverBool = true := by decide
  have hlen25 : grinberg46Faces.length = 25 := by decide
  have hcover : ∀ d : grinberg46Graph.Dart, ∃ c ∈ grinberg46Faces, d.toProd ∈ cyclePairs c := by
    intro d
    let u := d.fst
    let v := d.snd
    have hu_chk := (List.all_eq_true.mp hchkC) u (List.mem_finRange u)
    obtain ⟨v₀, v₁, v₂, htu, hu_chk⟩ := exists_triple_of_match hu_chk
    obtain ⟨f₀, f₁, f₂, -, hu_chk⟩ := exists_triple_of_match hu_chk
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hu_chk
    rcases hu_chk with ⟨⟨⟨pr₀, hpr₀, heq₀⟩, ⟨pr₁, hpr₁, heq₁⟩⟩, ⟨pr₂, hpr₂, heq₂⟩⟩
    have hv_mem : v ∈ [v₀, v₁, v₂] := htu ▸ d.adj
    have hd_eq : (u, v) = d.toProd := Prod.eta d.toProd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    have hfinish : ∀ {f : Fin 25} {pr : Fin 46 × Fin 46},
        pr ∈ cyclePairs (grinberg46Faces.getD f.val []) → pr = d.toProd →
        ∃ c ∈ grinberg46Faces, d.toProd ∈ cyclePairs c := fun {f pr} hpr heq => by
      refine ⟨grinberg46Faces[f.val]'(by omega), List.getElem_mem _, ?_⟩
      rw [List.getD_eq_getElem grinberg46Faces [] (by omega)] at hpr
      exact heq ▸ hpr
    rcases hv_mem with rfl | rfl | rfl
    · exact hfinish hpr₀ (heq₀.trans hd_eq)
    · exact hfinish hpr₁ (heq₁.trans hd_eq)
    · exact hfinish hpr₂ (heq₂.trans hd_eq)
  have hsumF : (grinberg46Faces.map List.length).sum =
      Fintype.card (grinberg46Graph.Dart) := by
    rw [hcardD]; decide
  have hcov := faceSet_of_cycle_cover grinberg46Rot
    (fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)) (fun _ => rfl)
    grinberg46Faces hvalid hadj hcover hsumF
  have hiso0 : isoCount grinberg46Graph = 0 := isoCount_eq_zero_of_pos_degree grinberg46Graph
    fun u => by rw [hdeg u]; omega
  have hF25 : faceCount grinberg46Rot = 25 := by
    have hb := rotationSystem_basic_and_bridge_laws grinberg46Graph
    exact ((hb.right.right.right grinberg46Rot).right hiso0).trans
      (hcov.left.trans hlen25)
  have hcomp1 : graphCompCount grinberg46Graph = 1 :=
    (rotationSystem_basic_and_bridge_laws grinberg46Graph).right.left.mpr hconn
  have hg0 : eulerGenus grinberg46Rot = 0 := by
    have heul := (euler_poincare_and_deleteEdge_laws grinberg46Rot).right.right.left
    have hV46 : Fintype.card (Fin 46) = 46 := Fintype.card_fin 46
    omega
  have hf5 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 :=
    (hcov.right.right 5).trans (by decide)
  have hf8 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 :=
    (hcov.right.right 8).trans (by decide)
  have hf9 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 :=
    (hcov.right.right 9).trans (by decide)
  have hcol5 : grinberg46Graph.Colorable 5 :=
    heawood_planar_five_colorable grinberg46Graph ⟨grinberg46Rot, hg0⟩
  have hnotHam : ¬ grinberg46Graph.IsHamiltonian := by
    intro hHam
    obtain ⟨v₀, w, hw⟩ := hHam (by decide)
    obtain ⟨Fin_set, Fout_set, hdisj, hunion, -, -, -, -, hZ⟩ :=
      grinberg_hamiltonian_face_identity grinberg46Rot hconn hg0 hw
    have himg_eq : (dartFaceSet grinberg46Rot).image Finset.card = {5, 8, 9} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨O, hO, rfl⟩
        obtain ⟨c, hc, -, hclen⟩ := hcov.right.left O hO
        have hmem_c : ∀ c ∈ grinberg46Faces, c.length = 5 ∨ c.length = 8 ∨ c.length = 9 := by
          decide
        rw [hclen]; exact hmem_c c hc
      · rintro (rfl | rfl | rfl)
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
    have hZ' : ∑ k ∈ ({5, 8, 9} : Finset ℕ),
        ((k : ℤ) - 2) *
          (((Fin_set.filter fun O => O.card = k).card : ℤ) -
            ((Fout_set.filter fun O => O.card = k).card : ℤ)) = 0 := himg_eq ▸ hZ
    simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)),
      Finset.sum_singleton] at hZ'
    have h9_sum : (Fin_set.filter fun O => O.card = 9).card +
        (Fout_set.filter fun O => O.card = 9).card = 1 := by
      have hdisj9 : Disjoint (Fin_set.filter fun O => O.card = 9)
          (Fout_set.filter fun O => O.card = 9) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc (Fin_set.filter fun O => O.card = 9).card +
            (Fout_set.filter fun O => O.card = 9).card
          = ((Fin_set.filter fun O => O.card = 9) ∪
              (Fout_set.filter fun O => O.card = 9)).card :=
            (Finset.card_union_of_disjoint hdisj9).symm
        _ = ((Fin_set ∪ Fout_set).filter fun O => O.card = 9).card := by rw [← Finset.filter_union]
        _ = ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card := by rw [hunion]
        _ = 1 := hf9
    generalize (Fin_set.filter fun O => O.card = 5).card = a5,
      (Fout_set.filter fun O => O.card = 5).card = b5,
      (Fin_set.filter fun O => O.card = 8).card = a8,
      (Fout_set.filter fun O => O.card = 8).card = b8,
      (Fin_set.filter fun O => O.card = 9).card = a9,
      (Fout_set.filter fun O => O.card = 9).card = b9 at hZ' h9_sum
    have hmul : (a9 : ℤ) - (b9 : ℤ) =
        3 * -(((a5 : ℤ) - b5) + 2 * ((a8 : ℤ) - b8) + 2 * ((a9 : ℤ) - b9)) := by
      have hlin : 3 * (((a5 : ℤ) - b5) + 2 * ((a8 : ℤ) - b8) + 2 * ((a9 : ℤ) - b9)) +
          ((a9 : ℤ) - b9) = 0 := by
        rw [← hZ']; push_cast; ring
      exact (eq_neg_of_add_eq_zero_right hlin).trans (by ring)
    have hmod : ((a9 : ℤ) - (b9 : ℤ)) % 3 = 0 := by rw [hmul, Int.mul_emod_right]
    rcases a9 with _ | _ | a9
    · rw [Nat.zero_add] at h9_sum; subst h9_sum; exact absurd hmod (by decide)
    · have hb0 : b9 = 0 := Nat.add_left_cancel (n := 1) h9_sum
      subst hb0; exact absurd hmod (by decide)
    · have hle : 2 ≤ 1 := (Nat.le_add_left 2 a9).trans (h9_sum ▸ Nat.le_add_right (a9 + 2) b9)
      exact absurd hle (by decide)
  exact ⟨hconn, h3conn, hdeg, hE69, hg0, hF25, hf5, hf8, hf9, hcol5, hnotHam⟩

end GrinbergTheorem

end Cslib.Combinatorics.PlanarAndRotationSystems
