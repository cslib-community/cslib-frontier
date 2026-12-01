/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.ThreePathRestriction
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ComponentOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn

/-!
# Three choices through a separating pair

The prescribed darts into three disjoint vertex sets determine opposite cyclic orders
at two marked ends. The connecting paths are extracted inside the sets. A direct edge
between the two ends can take the place of any such path.
`HasRegularContacts.rotationDistance_lt_iff_of_separating_components` gives reversed rank
comparisons for an arbitrary family of component and direct-edge representatives.
Sorting a finite list of the other choices at either end therefore gives opposite lists
when both ranks are measured from the same reference choice.

At a marked terminal, the darts from any one component side form a single clockwise
interval when the order is cut at a dart outside the side. This is the consecutive
block assertion of [FulekKynclPalvolgyi2017], §3, Claim B, in first-hit ranks.
The ordered tail of an augmented side recovers the original darts in that interval.
One ordering of the pieces reconstructs the clockwise dart lists at the two marked
terminals, with the order of the pieces reversed at the second terminal.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

/-- Three choices through a separating pair occur in opposite orders at its two marked
ends. Each choice is either a direct indexed edge or a pair of prescribed darts admitting
a connecting path in its own induced vertex set. These sets avoid the two ends and are
pairwise disjoint, as for distinct components after deleting the two ends. This is the
triple comparison used for the component orders in [FulekKynclPalvolgyi2017], §3, Claim B. -/
theorem HasRegularContacts.opposite_orders_of_induced_reachable {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    {u v : ℕ} (huv : u ≠ v) (hu : marked u) (hv : marked v)
    (a b : Fin 3 → Dart G) (ha : ∀ k, (a k).vertex = u) (hb : ∀ k, (b k).vertex = v)
    (haInj : Function.Injective fun k => (a k).1)
    (S : Fin 3 → Set ℕ) (hdisjoint : Pairwise (fun i j => Disjoint (S i) (S j)))
    (havoid : ∀ k, u ∉ S k ∧ v ∉ S k)
    (hpath : ∀ k, b k = (a k).reverse ∨
      ∃ (ha' : (a k).reverse.vertex ∈ S k) (hb' : (b k).reverse.vertex ∈ S k),
        (G.toSimpleGraph.induce (S k)).Reachable
          ⟨(a k).reverse.vertex, ha'⟩ ⟨(b k).reverse.vertex, hb'⟩) :
    a 1 ∈ r.rotationInterval (a 0) (a 2) ↔ b 1 ∉ r.rotationInterval (b 0) (b 2) := by
  classical
  have chooseArm (k : Fin 3) : ∃ n : ℕ, ∃ (path : Fin (n + 1) → Dart G) (site : Fin n → ℕ),
      path 0 = a k ∧ (path (Fin.last n)).reverse = b k ∧
      (∀ i, (path i).vertex = Fin.cases u site i) ∧
      (∀ i, (path i).reverse.vertex = Fin.lastCases v site i) ∧
      Function.Injective (fun i => (path i).1) ∧
      Function.Injective site ∧ ∀ i, site i ∈ S k := by
    rcases hpath k with hDirect | ⟨ha', hb', hr⟩
    · refine ⟨0, fun _ => a k, Fin.elim0, rfl, hDirect.symm,
        fun i => Fin.eq_zero i ▸ ha k, fun i => Fin.eq_zero i ▸ hDirect ▸ hb k,
        fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm,
        fun i => i.elim0, fun i => i.elim0⟩
    · have hab : a k ≠ b k := fun h => huv ((ha k).symm.trans
        ((congrArg Dart.vertex h).trans (hb k)))
      obtain ⟨n, path, site, hfirst, hlast, hs, ht, hi, hj, hre⟩ :=
        Dart.exists_path_of_induced_reachable (a k) (b k) (ha k ▸ (havoid k).1)
          (hb k ▸ (havoid k).2) hab ha' hb' hr
      exact ⟨n, path, site, hfirst, hlast, by simpa only [ha k] using hs,
        by simpa only [hb k] using ht, hi, hj, fun i => (hre i).choose⟩
  choose length path site first last start finish injectiveEdges injectiveSite siteMem
    using chooseArm
  have outside (k : Fin 3) (i : Fin (length k)) : site k i ≠ u ∧ site k i ≠ v :=
    ⟨fun h => (havoid k).1 (h ▸ siteMem k i), fun h => (havoid k).2 (h ▸ siteMem k i)⟩
  have contained (k : Fin 3) (i : Fin (length k + 1)) (tag : Bool) :
      Dart.vertex (G := G) ((path k i).1, tag) = u ∨
        Dart.vertex (G := G) ((path k i).1, tag) = v ∨
        Dart.vertex (G := G) ((path k i).1, tag) ∈ S k := by
    rcases Dart.eq_or_eq_reverse_of_edge_eq (d := ((path k i).1, tag)) (e := path k i) rfl with
      hd | hd
    · rw [hd, start]
      exact Fin.cases (Or.inl rfl) (fun j => Or.inr (Or.inr (siteMem k j))) i
    · rw [hd, finish]
      exact Fin.lastCases (by simp [Fin.lastCases_last])
        (fun j => by simp [Fin.lastCases_castSucc, siteMem k j]) i
  have sharedFirst {k l : Fin 3} (hkl : k ≠ l) (i : Fin (length k + 1))
      (j : Fin (length l + 1)) (he : (path k i).1 = (path l j).1) : i = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ t =>
      have hm := contained l j (path k t.succ).2
      rw [← he, Prod.mk.eta, start k t.succ] at hm
      exact hm.elim (fun h => ((outside k t).1 h).elim) fun h =>
        h.elim (fun h => ((outside k t).2 h).elim)
          fun h => (Set.disjoint_left.mp (hdisjoint hkl) (siteMem k t) h).elim
  have edgeNe {k l : Fin 3} (hkl : k ≠ l) (i : Fin (length k + 1)) (j : Fin (length l + 1)) :
      (path k i).1 ≠ (path l j).1 := fun he => by
    rw [sharedFirst hkl i j he, sharedFirst hkl.symm j 0 he.symm, first, first] at he
    exact hkl (haInj he)
  have allEdges : Function.Injective (fun p : (k : Fin 3) × Fin (length k + 1) =>
      (path p.1 p.2).1) := fun ⟨k, i⟩ ⟨l, j⟩ he => by
    rcases eq_or_ne k l with rfl | hkl
    · exact congrArg (Sigma.mk k) (injectiveEdges k he)
    · exact (edgeNe hkl i j he).elim
  have allSites : Function.Injective (fun p : (k : Fin 3) × Fin (length k) =>
      site p.1 p.2) := fun ⟨k, i⟩ ⟨l, j⟩ he => by
    dsimp only at he
    rcases eq_or_ne k l with rfl | hkl
    · exact congrArg (Sigma.mk k) (injectiveSite k he)
    · exact (Set.disjoint_left.mp (hdisjoint hkl) (siteMem k i) (he.symm ▸ siteMem l j)).elim
  have even (k l : Fin 3) (hkl : k ≠ l) (i : Fin (length k + 1)) (j : Fin (length l + 1)) :
      (D.route (path k i).1).intersectionParity (D.route (path l j).1) = false := by
    apply heven _ _ (edgeNe hkl i j)
    by_cases hIndependent : ∀ t s : Bool,
        Dart.vertex (G := G) ((path k i).1, t) ≠ Dart.vertex (G := G) ((path l j).1, s)
    · exact Or.inl hIndependent
    · push Not at hIndependent
      obtain ⟨t, s, he⟩ := hIndependent
      refine Or.inr ⟨t, s, he, ?_⟩
      rcases contained k i t with h | h | h
      · exact h ▸ hu
      · exact h ▸ hv
      · rcases contained l j s with h' | h' | h'
        · exact (he.trans h') ▸ hu
        · exact (he.trans h') ▸ hv
        · exact (Set.disjoint_left.mp (hdisjoint hkl) h (he.symm ▸ h')).elim
  simpa only [first, last] using
    hD.opposite_three_path_orders hsimple hR hG huv path site start finish allSites outside
      allEdges even

/-- From a common reference choice, the ranks of different separating components are reversed
at the two marked vertices. A choice is either a component of the graph with the two vertices
deleted, represented by darts entering it at both ends, or one indexed direct edge. The result
applies to any representatives of the stated choices. -/
theorem HasRegularContacts.rotationDistance_lt_iff_of_separating_components {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    {u v : ℕ} (huv : u ≠ v) (hu : marked u) (hv : marked v)
    {ι : Type*} (a b : ι → Dart G) (ha : ∀ k, (a k).vertex = u)
    (hb : ∀ k, (b k).vertex = v) (haInj : Function.Injective fun k => (a k).1)
    (component : ι → Option
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (hcomponents : ∀ ⦃i j C⦄, component i = some C → component j = some C → i = j)
    (hports : ∀ k, match component k with
      | none => b k = (a k).reverse
      | some C => (a k).reverse.vertex ∈ Subtype.val '' C.supp ∧
          (b k).reverse.vertex ∈ Subtype.val '' C.supp)
    {o i j : ι} (hoi : o ≠ i) (hoj : o ≠ j) :
    r.rotationDistance (a o) (a i) < r.rotationDistance (a o) (a j) ↔
      r.rotationDistance (b o) (b j) < r.rotationDistance (b o) (b i) := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · simp
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}
  let projection : K →g G.toSimpleGraph := (SimpleGraph.Embedding.induce _).toHom
  let S (k : ι) : Set ℕ := (component k).elim ∅ (fun C => projection '' C.supp)
  have avoid (k : ι) : u ∉ S k ∧ v ∉ S k := by
    cases hc : component k with
    | none => simp [S, hc]
    | some C =>
      simp only [S, hc, Option.elim_some]
      exact ⟨fun ⟨w, _, he⟩ => w.property.1 he, fun ⟨w, _, he⟩ => w.property.2 he⟩
  have disjoint : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro x y hxy
    cases hc : component x with
    | none => simp [S, hc]
    | some C =>
      cases he : component y with
      | none => simp [S, he]
      | some E =>
        have hCE' := SimpleGraph.pairwise_disjoint_supp_connectedComponent K fun (h : C = E) =>
          hxy (hcomponents hc (h.symm ▸ he))
        simp only [S, hc, he, Option.elim_some, Set.disjoint_left]
        rintro w ⟨p, hp, rfl⟩ ⟨q, hq, hw⟩
        exact Set.disjoint_left.mp hCE' hp (Subtype.ext hw ▸ hq)
  have paths (k : ι) : b k = (a k).reverse ∨
      ∃ (ha' : (a k).reverse.vertex ∈ S k) (hb' : (b k).reverse.vertex ∈ S k),
        (G.toSimpleGraph.induce (S k)).Reachable
          ⟨(a k).reverse.vertex, ha'⟩ ⟨(b k).reverse.vertex, hb'⟩ := by
    have hp := hports k
    cases hc : component k with
    | none => exact Or.inl (by simpa only [hc] using hp)
    | some C =>
      have hSk : S k = projection '' C.supp := by simp only [S, hc, Option.elim_some]
      simp only [hc] at hp
      rw [hSk]
      exact Or.inr ⟨hp.1, hp.2, C.reachable_induce_image projection hp.1 hp.2⟩
  have aNe {x y : ι} (hxy : x ≠ y) : a x ≠ a y :=
    fun he => hxy (haInj (congrArg Prod.fst he))
  have bNe {x y : ι} (hxy : x ≠ y) : b x ≠ b y := by
    intro he
    have shared := congrArg (fun d : Dart G => d.reverse.vertex) he
    rcases paths x with hx | ⟨_, hx, _⟩ <;> rcases paths y with hy | ⟨_, hy, _⟩
    · exact aNe hxy (by
        simpa only [Dart.reverse_reverse] using congrArg Dart.reverse (hx.symm.trans (he.trans hy)))
    · rw [hx, Dart.reverse_reverse, ha] at shared
      exact (avoid y).1 (shared.symm ▸ hy)
    · rw [hy, Dart.reverse_reverse, ha] at shared
      exact (avoid x).1 (shared ▸ hx)
    · exact Set.disjoint_left.mp (disjoint hxy) hx (shared.symm ▸ hy)
  let triple : Fin 3 → ι := ![o, i, j]
  have htriple : Function.Injective triple := by
    intro x y he
    fin_cases x <;> fin_cases y <;> dsimp [triple] at he
    all_goals first | rfl | exact absurd he ‹_› | exact absurd he.symm ‹_›
  have compare :
      a i ∈ r.rotationInterval (a o) (a j) ↔ b i ∉ r.rotationInterval (b o) (b j) :=
    hD.opposite_orders_of_induced_reachable hsimple hR hG heven huv hu hv
      (a ∘ triple) (b ∘ triple) (fun k => ha (triple k)) (fun k => hb (triple k))
      (haInj.comp htriple) (S ∘ triple) (fun _ _ h => disjoint (htriple.ne h))
      (fun k => avoid (triple k)) (fun k => paths (triple k))
  rw [r.mem_rotationInterval_iff_lt_distance _ _ _ ((ha o).trans (ha i).symm)
      ((ha o).trans (ha j).symm) (aNe hoi) (aNe hij) (aNe hoj),
    r.mem_rotationInterval_iff_lt_distance _ _ _ ((hb o).trans (hb i).symm)
      ((hb o).trans (hb j).symm) (bNe hoi) (bNe hij) (bNe hoj)] at compare
  have rankNe : r.rotationDistance (b o) (b i) ≠ r.rotationDistance (b o) (b j) :=
    fun he => bNe hij ((r.rotationDistance_eq_iff_eq _ _ _ ((hb o).trans (hb i).symm)
      ((hb o).trans (hb j).symm)).mp he)
  exact compare.trans (by omega)

private theorem pairwise_mergeSort_by_nat {α : Type*} (xs : List α) (rank : α → ℕ) :
    (xs.mergeSort (fun i j => decide (rank i ≤ rank j))).Pairwise (fun i j => rank i ≤ rank j) := by
  exact (List.pairwise_mergeSort (le := fun i j => decide (rank i ≤ rank j))
    (fun i j k hij hjk => decide_eq_true (le_trans (of_decide_eq_true hij)
      (of_decide_eq_true hjk))) (fun i j => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _) xs).imp (fun h => of_decide_eq_true h)

/-- Sorting separating pieces from a common reference piece at the two marked ends
gives opposite lists. Each piece is represented at both ends by actual incident darts,
and the reference piece is omitted from the list being sorted. Direct indexed edges
participate in the same order as pieces with an interior component. -/
theorem HasRegularContacts.mergeSort_eq_reverse_of_separating_components {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    {u v : ℕ} (huv : u ≠ v) (hu : marked u) (hv : marked v)
    {ι : Type*} (a b : ι → Dart G) (ha : ∀ k, (a k).vertex = u)
    (hb : ∀ k, (b k).vertex = v) (haInj : Function.Injective fun k => (a k).1)
    (component : ι → Option
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (hcomponents : ∀ ⦃i j C⦄, component i = some C → component j = some C → i = j)
    (hports : ∀ k, match component k with
      | none => b k = (a k).reverse
      | some C => (a k).reverse.vertex ∈ Subtype.val '' C.supp ∧
          (b k).reverse.vertex ∈ Subtype.val '' C.supp)
    (o : ι) (pieces : List ι) (ho : o ∉ pieces) :
    let fromA (k : ι) := r.rotationDistance (a o) (a k)
    let fromB (k : ι) := r.rotationDistance (b o) (b k)
    pieces.mergeSort (fun i j => decide (fromB i ≤ fromB j)) =
      (pieces.mergeSort (fun i j => decide (fromA i ≤ fromA j))).reverse := by
  intro fromA fromB
  let order (rank : ι → ℕ) := pieces.mergeSort (fun i j => decide (rank i ≤ rank j))
  have hperm (rank : ι → ℕ) : (order rank).Perm pieces := List.mergeSort_perm _ _
  have sorted (rank : ι → ℕ) := pairwise_mergeSort_by_nat pieces rank
  have reverseLE {i j : ι} (hi : i ∈ pieces) (hj : j ∈ pieces) :
      fromA i ≤ fromA j ↔ fromB j ≤ fromB i := by
    have hne {k : ι} (hk : k ∈ pieces) : o ≠ k := fun he => ho (he.symm ▸ hk)
    simpa only [fromA, fromB, not_lt] using
      not_congr (hD.rotationDistance_lt_iff_of_separating_components hsimple hR hG heven
        huv hu hv a b ha hb haInj component hcomponents hports (hne hj) (hne hi))
  have revPerm : (order fromA).reverse.Perm pieces :=
    (List.reverse_perm _).trans (hperm fromA)
  have revSorted : (order fromA).reverse.Pairwise (fun i j => fromB i ≤ fromB j) :=
    List.pairwise_reverse.mpr ((sorted fromA).imp_of_mem fun hi hj he =>
      (reverseLE ((hperm fromA).mem_iff.mp hi) ((hperm fromA).mem_iff.mp hj)).mp he)
  change order fromB = (order fromA).reverse
  refine ((hperm fromB).trans revPerm.symm).eq_of_pairwise ?_ (sorted fromB) revSorted
  intro i j hi hj hij hji
  have hEq := le_antisymm
    ((reverseLE ((hperm fromB).mem_iff.mp hi) (revPerm.mem_iff.mp hj)).mpr hji)
    ((reverseLE (revPerm.mem_iff.mp hj) ((hperm fromB).mem_iff.mp hi)).mpr hij)
  exact haInj (congrArg Prod.fst ((r.rotationDistance_eq_iff_eq _ _ _
    ((ha o).trans (ha i).symm) ((ha o).trans (ha j).symm)).mp hEq))

private theorem separatorSide_rank_interval_at_terminal {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u v t : ℕ} (s : {w : ℕ // w ≠ t}) (ht : t ∈ G.vertices) (hs : s.val ∈ G.vertices)
    (hpair : ∀ w, w ≠ t ∧ w ≠ s.val ↔ w ≠ u ∧ w ≠ v) (hm : marked t)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (o w : Dart G) (ho : o.vertex = t) (hw : w.vertex = t)
    (hoC : o.1 ∉ G.separatorSideEdges u v (G.separatorComponentVertices u v C))
    (hwC : w.1 ∈ G.separatorSideEdges u v (G.separatorComponentVertices u v C)) :
    let edges := G.separatorSideEdges u v (G.separatorComponentVertices u v C)
    ∃ a b : Dart G, a.vertex = t ∧ b.vertex = t ∧ a.1 ∈ edges ∧ b.1 ∈ edges ∧
      ∀ d : Dart G, d.vertex = t → (d.1 ∈ edges ↔
        r.rotationDistance o a ≤ r.rotationDistance o d ∧
          r.rotationDistance o d ≤ r.rotationDistance o b) := by
  intro edges
  let S := G.separatorComponentVertices u v C
  have enter (d : Dart G) (hd : d.vertex = t) :
      d.1 ∈ edges ↔ d.reverse.vertex ∈ Subtype.val '' C.supp := by
    have hnot : d.vertex ∉ S := by
      rw [hd]
      rintro h
      obtain ⟨x, _, hx⟩ := ((mem_separatorComponentVertices C _).mp h).2
      exact ((hpair _).mpr x.property).1 hx
    have hrev : d.reverse.vertex ∈ S ↔
        d.reverse.vertex ∈ Subtype.val '' C.supp :=
      (mem_separatorComponentVertices C _).trans
        ⟨And.right, fun h => ⟨RotationSystem.vertex_mem hG d.reverse, h⟩⟩
    change d.1 ∈ G.separatorSideEdges u v S ↔ _
    refine (mem_separatorSideEdges_component C hG d.1).trans ?_
    rcases d with ⟨e, tag⟩
    cases tag
    · exact (or_iff_right hnot).trans hrev
    · exact (or_iff_left hnot).trans hrev
  have hparity (e f : Fin G.edges.length) (hne : e ≠ f)
      (hmeet : ∀ i j : Bool, Dart.vertex (G := G) (e, i) = Dart.vertex (f, j) →
        Dart.vertex (e, i) = t) : (D.route e).intersectionParity (D.route f) = false := by
    apply heven e f hne
    by_cases h : ∀ i j : Bool, Dart.vertex (G := G) (e, i) ≠ Dart.vertex (f, j)
    · exact Or.inl h
    · push Not at h
      obtain ⟨i, j, he⟩ := h
      exact Or.inr ⟨i, j, he, hmeet i j he ▸ hm⟩
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}
  let H := (G.toSimpleGraph.induce {w | w ≠ t}).induce {w | w ≠ s}
  let flatten : H ≃g K := {
    toEquiv :=
      ⟨fun w => ⟨w.val.val, (hpair _).mp
          ⟨w.val.property, fun h => w.property (Subtype.ext h)⟩⟩,
        fun w => ⟨⟨w.val, ((hpair _).mpr w.property).1⟩,
          fun h => ((hpair _).mpr w.property).2 (congrArg Subtype.val h)⟩,
        fun _ => Subtype.ext (Subtype.ext rfl), fun _ => Subtype.ext rfl⟩
    map_rel_iff' := Iff.rfl }
  let C' := flatten.symm.connectedComponentEquiv C
  have hlabels : Subtype.val '' (Subtype.val '' C'.supp) = Subtype.val '' C.supp := by
    let lift := C.isoEquivSupp flatten.symm
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨(lift.symm ⟨y, hy⟩).val, (lift.symm ⟨y, hy⟩).property, h⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(lift ⟨y, hy⟩).val.val, ⟨(lift ⟨y, hy⟩).val, (lift ⟨y, hy⟩).property, rfl⟩, rfl⟩
  have henter (d : Dart G) (hd : d.vertex = t) :
      d.1 ∈ edges ↔ d.reverse.vertex ∈ Subtype.val '' (Subtype.val '' C'.supp) := by
    rw [hlabels]
    exact enter d hd
  obtain ⟨a, b, ha, hb, haC, hbC, hinterval⟩ :=
    ClosedPassages.exists_separating_component_rank_interval hR hD hsimple hvertices
      (RotationSystem.vertex_mem hG) hparity s C' o w ho hw
      (fun h => hoC ((henter o ho).mpr h)) ((henter w hw).mp hwC)
      (fun d _ _ hd => reachable_delete_of_isVertexConnected hconn
        (RotationSystem.vertex_mem hG d.reverse) hs ht hd s.property)
  exact ⟨a, b, ha, hb, (henter a ha).mpr haC, (henter b hb).mpr hbC,
    fun d hd => (henter d hd).trans (hinterval d hd)⟩

/-- At either marked terminal of a separating pair, the darts of a component side form
one inclusive clockwise rank interval based at any dart belonging to another piece. -/
theorem HasRegularContacts.exists_separatorSide_rank_interval {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u v z : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (huv : u ≠ v)
    (hz : z = u ∨ z = v) (hm : marked z)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (o w : Dart G) (ho : o.vertex = z) (hw : w.vertex = z)
    (hoC : o.1 ∉ G.separatorSideEdges u v (G.separatorComponentVertices u v C))
    (hwC : w.1 ∈ G.separatorSideEdges u v (G.separatorComponentVertices u v C)) :
    let edges := G.separatorSideEdges u v (G.separatorComponentVertices u v C)
    ∃ a b : Dart G, a.vertex = z ∧ b.vertex = z ∧ a.1 ∈ edges ∧ b.1 ∈ edges ∧
      ∀ d : Dart G, d.vertex = z → (d.1 ∈ edges ↔
        r.rotationDistance o a ≤ r.rotationDistance o d ∧
          r.rotationDistance o d ≤ r.rotationDistance o b) := by
  rcases hz with rfl | rfl
  · exact separatorSide_rank_interval_at_terminal hD hsimple hR hvertices hG heven hconn
      ⟨v, huv.symm⟩ hu hv (fun _ => Iff.rfl) hm C o w ho hw hoC hwC
  · exact separatorSide_rank_interval_at_terminal hD hsimple hR hvertices hG heven hconn
      ⟨u, huv⟩ hv hu (fun _ => and_comm) hm C o w ho hw hoC hwC

private theorem piece_rank_interval {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u z : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (hz : z = u ∨ z = v.val) (hm : marked z)
    (edges : Finset (Fin G.edges.length)) (o w : Dart G) (ho : o.vertex = z) (hw : w.vertex = z)
    (hout : o.1 ∉ edges) (hin : w.1 ∈ edges)
    (hshape : edges = {w.1} ∨ ∃ C :
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent,
        edges = G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C)) :
    ∃ a b : Dart G, a.vertex = z ∧ b.vertex = z ∧ a.1 ∈ edges ∧ b.1 ∈ edges ∧
      ∀ d : Dart G, d.vertex = z → (d.1 ∈ edges ↔
        r.rotationDistance o a ≤ r.rotationDistance o d ∧
          r.rotationDistance o d ≤ r.rotationDistance o b) := by
  rcases hshape with hsingle | ⟨C, hside⟩
  · refine ⟨w, w, hw, hw, hin, hin, fun d hd => ?_⟩
    rw [hsingle, Finset.mem_singleton, ← le_antisymm_iff,
      r.rotationDistance_eq_iff_eq o w d (ho.trans hw.symm) (ho.trans hd.symm)]
    constructor
    · intro h
      rcases Dart.eq_or_eq_reverse_of_edge_eq h with he | he
      · exact he.symm
      · exact (hD.reverse_vertex_ne w ((congrArg Dart.vertex he).symm.trans
          (hd.trans hw.symm))).elim
    · exact fun h => congrArg Prod.fst h.symm
  · rw [hside] at hout hin ⊢
    exact hD.exists_separatorSide_rank_interval hsimple hR hvertices hG heven hconn
      hu hv v.property.symm hz hm C o w ho hw hout hin

/-- At a marked terminal, comparing representatives of two disjoint separator pieces
compares every pair of darts in those pieces, measured from a cut outside both.
A piece can be the side of a component or the singleton of an edge occurrence. -/
private theorem HasRegularContacts.rotationDistance_lt_iff_of_piece_representatives {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u z : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (hz : z = u ∨ z = v.val) (hm : marked z)
    {ι : Type*} (pieces : ι → Finset (Fin G.edges.length)) (port : ι → Dart G)
    (hport : ∀ i, (port i).vertex = z ∧ (port i).1 ∈ pieces i)
    (hpieces : ∀ i, pieces i = {(port i).1} ∨ ∃ C :
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent,
        pieces i = G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C))
    {i j : ι} (hij : Disjoint (pieces i) (pieces j))
    (o : Dart G) (ho : o.vertex = z) (hoi : o.1 ∉ pieces i) (hoj : o.1 ∉ pieces j)
    {x y : Dart G} (hx : x.vertex = z) (hy : y.vertex = z)
    (hxi : x.1 ∈ pieces i) (hyj : y.1 ∈ pieces j) :
    r.rotationDistance o x < r.rotationDistance o y ↔
      r.rotationDistance o (port i) < r.rotationDistance o (port j) := by
  let rank := r.rotationDistance o
  have bounds (k : ι) (hok : o.1 ∉ pieces k) :
      ∃ a b : Dart G, a.vertex = z ∧ b.vertex = z ∧ a.1 ∈ pieces k ∧ b.1 ∈ pieces k ∧
        ∀ d : Dart G, d.vertex = z → (d.1 ∈ pieces k ↔ rank a ≤ rank d ∧ rank d ≤ rank b) := by
    exact piece_rank_interval hD hsimple hR hvertices hG heven hconn v hu hv hz hm
      (pieces k) o (port k) ho (hport k).1 hok (hport k).2 (hpieces k)
  obtain ⟨a, b, ha, _, hai, _, hI⟩ := bounds i hoi
  obtain ⟨c, d, hc, _, hcj, _, hJ⟩ := bounds j hoj
  have hcOut : ¬(rank a ≤ rank c ∧ rank c ≤ rank b) :=
    fun h => Finset.disjoint_left.mp hij ((hI c hc).mpr h) hcj
  have haOut : ¬(rank c ≤ rank a ∧ rank a ≤ rank d) :=
    fun h => Finset.disjoint_left.mp hij hai ((hJ a ha).mpr h)
  have hX := (hI x hx).mp hxi
  have hY := (hJ y hy).mp hyj
  have hpi := (hI (port i) (hport i).1).mp (hport i).2
  have hpj := (hJ (port j) (hport j).1).mp (hport j).2
  change rank x < rank y ↔ rank (port i) < rank (port j)
  omega

/-- At a marked terminal, a smaller drawing that retains the original outgoing directions
orders the darts of a component side from its marker as the original rotation orders them
from any outside dart. Both the marker direction and the original cut must come from
outside the side. -/
private theorem HasRegularContacts.rotationDistance_lt_iff_of_separatorSide {G H : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent)
    {A : PolygonalDrawing H} {s : RotationSystem H} (hA : A.Realizes s) (lift : Dart H ↪ Dart G)
    (hlift : ∀ d, (lift d).vertex = d.vertex ∧ A.direction d = D.direction (lift d))
    (m : Dart H) (o : Dart G) (hz : m.vertex = u ∨ m.vertex = v.val) (hm : marked m.vertex)
    (ho : o.vertex = m.vertex)
    (hmC : (lift m).1 ∉ G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C))
    (hoC : o.1 ∉ G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C))
    {x y : Dart H} (hx : x.vertex = m.vertex) (hy : y.vertex = m.vertex)
    (hxC : (lift x).1 ∈ G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C))
    (hyC : (lift y).1 ∈ G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C)) :
    s.rotationDistance m x < s.rotationDistance m y ↔
      r.rotationDistance o (lift x) < r.rotationDistance o (lift y) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hfiber (d : Dart H) (hd : d.vertex = m.vertex) : (lift d).vertex = (lift m).vertex :=
    (hlift d).1.trans (hd.trans (hlift m).1.symm)
  have hmx : m ≠ x := fun he => hmC (he ▸ hxC)
  have hmy : m ≠ y := fun he => hmC (he ▸ hyC)
  have hx' := (hlift x).1.trans hx
  have hy' := (hlift y).1.trans hy
  obtain ⟨a, b, _, _, _, _, hblock⟩ := hD.exists_separatorSide_rank_interval
    hsimple hR hvertices hG heven hconn hu hv v.property.symm hz hm C o (lift x) ho hx' hoC hxC
  have hxr := (hblock (lift x) hx').mp hxC
  have hyr := (hblock (lift y) hy').mp hyC
  have hmr : r.rotationDistance o (lift m) < r.rotationDistance o a ∨
      r.rotationDistance o b < r.rotationDistance o (lift m) := by
    by_contra! h
    exact hmC ((hblock (lift m) (hlift m).1).mpr h)
  rw [← s.mem_rotationInterval_iff_lt_distance m x y hx.symm hy.symm hmx hxy hmy,
    hA.rotationInterval_iff_of_direction_embedding hR lift hfiber (fun d _ => (hlift d).2.symm)
      hx.symm (hx.trans hy.symm) hmx hxy hmy,
    r.mem_rotationInterval_iff_ranks o (lift m) (lift x) (lift y)
      (ho.trans (hlift m).1.symm) (ho.trans hx'.symm) (ho.trans hy'.symm)
      (lift.injective.ne hmx) (lift.injective.ne hxy) (lift.injective.ne hmy)]
  omega

private theorem sourceTail_rank {G : Graph} (r : RotationSystem G) (o : Dart G)
    (i : Fin (Function.minimalPeriod r.rotate o - 1)) :
    r.rotationDistance o ((r.sourceTailEquiv o).symm i).val = i.val + 1 := by
  rw [r.sourceTailEquiv_symm_val, r.rotationDistance_pow, Nat.mod_eq_of_lt (by omega)]

private theorem sourceTail_pairwise {G : Graph} (r : RotationSystem G) (o : Dart G) :
    (r.sourceTail o).Pairwise
      (fun a b => r.rotationDistance o a < r.rotationDistance o b) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  rw [sourceTail_rank, sourceTail_rank]
  exact Nat.add_lt_add_right hij _

private theorem eq_of_pairwise_rank_and_mem {α : Type*} {rank : α → ℕ}
    {xs ys : List α} (hx : xs.Pairwise (fun a b => rank a < rank b))
    (hy : ys.Pairwise (fun a b => rank a < rank b)) (hmem : ∀ d, d ∈ xs ↔ d ∈ ys) :
    xs = ys := by
  classical
  have hne {a b : α} (h : rank a < rank b) : a ≠ b :=
    fun he => (ne_of_lt h) (congrArg rank he)
  exact (List.perm_ext_iff_of_nodup (hx.imp hne) (hy.imp hne)).mpr hmem |>.eq_of_pairwise
    (fun _ _ _ _ h h' => (lt_asymm h h').elim) hx hy

private theorem blocks_eq_sourceCycle {G : Graph} (r : RotationSystem G)
    (o cut first : Dart G) (hc : cut.vertex = o.vertex) (hf : first.vertex = o.vertex)
    (pick : Dart G → Bool) (hout : pick o = false) (hin : pick cut = true)
    (hfirst : pick first = true) (last : ℕ)
    (hblock : ∀ d, d.vertex = o.vertex → (pick d = true ↔
      r.rotationDistance o first ≤ r.rotationDistance o d ∧ r.rotationDistance o d ≤ last)) :
    (r.sourceTail o).filter pick ++ (r.sourceTail cut).filter (fun d => !pick d) =
      first :: r.sourceTail first := by
  let rank := r.rotationDistance o
  let inside := (r.sourceTail o).filter pick
  let outside := (r.sourceTail cut).filter (fun d => !pick d)
  have inside_mem (d : Dart G) : d ∈ inside ↔ d.vertex = o.vertex ∧ pick d = true := by
    simp only [inside, List.mem_filter, r.mem_sourceTail_iff]
    exact ⟨fun ⟨⟨hv, _⟩, hp⟩ => ⟨hv, hp⟩, fun ⟨hv, hp⟩ =>
      ⟨⟨hv, fun h => by rw [h, hout] at hp; contradiction⟩, hp⟩⟩
  have outside_mem (d : Dart G) : d ∈ outside ↔ d.vertex = o.vertex ∧ pick d = false := by
    have hn : (!pick d) = true ↔ pick d = false := by cases pick d <;> decide
    simp only [outside, List.mem_filter, r.mem_sourceTail_iff, hn]
    exact ⟨fun ⟨⟨hv, _⟩, hp⟩ => ⟨hv.trans hc, hp⟩, fun ⟨hv, hp⟩ =>
      ⟨⟨hv.trans hc.symm, fun h => by rw [h, hin] at hp; contradiction⟩, hp⟩⟩
  have outside_rank {d : Dart G} (hd : d ∈ outside) : rank d < rank first ∨ last < rank d := by
    obtain ⟨hv, hp⟩ := (outside_mem _).mp hd
    have h := fun hi => Bool.false_ne_true (hp.symm.trans ((hblock d hv).mpr hi))
    change ¬(rank first ≤ rank d ∧ rank d ≤ last) at h
    omega
  have cyclic (c : Dart G) (hc : c.vertex = o.vertex) (x y : Dart G)
      (hx : x.vertex = o.vertex) (hy : y.vertex = o.vertex)
      (hcx : c ≠ x) (hxy : x ≠ y) (hcy : c ≠ y) :
      r.rotationDistance c x < r.rotationDistance c y ↔
        (rank c < rank x ∧ rank x < rank y) ∨
          (rank x < rank y ∧ rank y < rank c) ∨
          (rank y < rank c ∧ rank c < rank x) := by
    rw [← r.mem_rotationInterval_iff_lt_distance c x y (hc.trans hx.symm) (hc.trans hy.symm)
      hcx hxy hcy, r.mem_rotationInterval_iff_ranks o c x y hc.symm hx.symm hy.symm hcx hxy hcy]
  have hIn : inside.Pairwise
      (fun x y => r.rotationDistance first x < r.rotationDistance first y) := by
    apply ((sourceTail_pairwise r o).filter pick).imp_of_mem
    intro x y hx hy h
    obtain ⟨hxv, hxp⟩ := (inside_mem _).mp hx
    obtain ⟨hyv, hyp⟩ := (inside_mem _).mp hy
    rw [r.rotationDistance_eq_sub_of_le hf.symm hxv.symm ((hblock x hxv).mp hxp).1,
      r.rotationDistance_eq_sub_of_le hf.symm hyv.symm ((hblock y hyv).mp hyp).1]
    have hlo := ((hblock x hxv).mp hxp).1
    change rank first ≤ rank x at hlo
    change rank x < rank y at h
    change rank x - rank first < rank y - rank first
    omega
  have hOut : outside.Pairwise
      (fun x y => r.rotationDistance first x < r.rotationDistance first y) := by
    apply ((sourceTail_pairwise r cut).filter (fun d => !pick d)).imp_of_mem
    intro x y hx hy h
    obtain ⟨hxv, hxp⟩ := (outside_mem _).mp hx
    obtain ⟨hyv, hyp⟩ := (outside_mem _).mp hy
    have hx' : pick x ≠ true := fun h => Bool.false_ne_true (hxp.symm.trans h)
    have hy' : pick y ≠ true := fun h => Bool.false_ne_true (hyp.symm.trans h)
    have hxy : x ≠ y := fun he => by rw [he] at h; exact (lt_irrefl _ h)
    have cmp := (cyclic cut hc x y hxv hyv (fun he => hx' (he ▸ hin))
      hxy (fun he => hy' (he ▸ hin))).mp h
    apply (cyclic first hf x y hxv hyv (fun he => hx' (he ▸ hfirst))
      hxy (fun he => hy' (he ▸ hfirst))).mpr
    have hcut := (hblock cut hc).mp hin
    have hfst := (hblock first hf).mp hfirst
    change rank first ≤ rank cut ∧ rank cut ≤ last at hcut
    change rank first ≤ rank first ∧ rank first ≤ last at hfst
    have hx := outside_rank hx
    have hy := outside_rank hy
    omega
  have cross (x) (hx : x ∈ inside) (y) (hy : y ∈ outside) :
      r.rotationDistance first x < r.rotationDistance first y := by
    obtain ⟨hxv, hxp⟩ := (inside_mem _).mp hx
    obtain ⟨hyv, hyp⟩ := (outside_mem _).mp hy
    have hy' : pick y ≠ true := fun h => Bool.false_ne_true (hyp.symm.trans h)
    have hfy : first ≠ y := fun he => hy' (he ▸ hfirst)
    by_cases hfx : first = x
    · rw [← hfx, r.rotationDistance_self]
      exact r.rotationDistance_pos_of_ne first y (hf.trans hyv.symm) hfy.symm
    · have hxy : x ≠ y := fun he => hy' (he ▸ hxp)
      apply (cyclic first hf x y hxv hyv hfx hxy hfy).mpr
      have hxs := (hblock x hxv).mp hxp
      change rank first ≤ rank x ∧ rank x ≤ last at hxs
      have hxl : rank first < rank x := lt_of_le_of_ne hxs.1 (fun h =>
        hfx ((r.rotationDistance_eq_iff_eq o first x hf.symm hxv.symm).mp h))
      have hy := outside_rank hy
      omega
  have hCycle : (first :: r.sourceTail first).Pairwise
      (fun x y => r.rotationDistance first x < r.rotationDistance first y) := by
    apply List.pairwise_cons.mpr
    refine ⟨fun y hy => ?_, sourceTail_pairwise r first⟩
    obtain ⟨hv, hn⟩ := (r.mem_sourceTail_iff _ _).mp hy
    rw [r.rotationDistance_self]
    exact r.rotationDistance_pos_of_ne first y hv.symm hn
  apply eq_of_pairwise_rank_and_mem (List.pairwise_append.mpr ⟨hIn, hOut, cross⟩) hCycle
  intro d
  rw [List.mem_append, inside_mem, outside_mem, List.mem_cons, r.mem_sourceTail_iff]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;>
      exact (eq_or_ne d first).elim Or.inl (fun h => Or.inr ⟨hv.trans hf.symm, h⟩)
  · intro h
    have hv : d.vertex = o.vertex := h.elim (fun he => he.symm ▸ hf)
      (fun hp => hp.1.trans hf)
    cases pick d
    · exact Or.inr ⟨hv, rfl⟩
    · exact Or.inl ⟨hv, rfl⟩

/-- At a marked terminal, reading a piece from an exterior cut and its complement
from an interior cut gives the original cyclic successor. The cuts can be any incident
darts on the indicated sides of the partition. -/
private theorem HasRegularContacts.formPerm_separatorPiece_eq {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u z : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (hz : z = u ∨ z = v.val) (hm : marked z) (piece : G.SeparatorPiece u v)
    (o cut : Dart G) (ho : o.vertex = z) (hc : cut.vertex = z)
    (hout : o.1 ∉ G.separatorPieceEdges u v piece) (hin : cut.1 ∈ G.separatorPieceEdges u v piece) :
    let edges := G.separatorPieceEdges u v piece
    let inside := (r.sourceTail o).filter fun d => decide (d.1 ∈ edges)
    let outside := (r.sourceTail cut).filter fun d => decide (d.1 ∉ edges)
    (inside ++ outside).Nodup ∧ ∀ d : Dart G, d.vertex = z →
      (inside ++ outside).formPerm d = r.rotate d := by
  intro edges inside outside
  have hshape : edges = {cut.1} ∨ ∃ C :
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent,
        edges = G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C) := by
    rcases piece with C | e
    · exact Or.inr ⟨C, rfl⟩
    · left
      change ({e} : Finset (Fin G.edges.length)) = {cut.1}
      rw [← Finset.mem_singleton.mp hin]
  obtain ⟨a, b, ha, _, hap, _, hI⟩ :=
    piece_rank_interval hD hsimple hR hvertices hG heven hconn v hu hv hz hm edges
      o cut ho hc hout hin hshape
  have hword : inside ++ outside = a :: r.sourceTail a := by
    have h := blocks_eq_sourceCycle r o cut a (hc.trans ho.symm) (ha.trans ho.symm)
      (fun d => decide (d.1 ∈ edges)) (decide_eq_false hout) (decide_eq_true hin)
      (decide_eq_true hap) (r.rotationDistance o b)
      (fun d hd => ⟨fun h => (hI d (hd.trans ho)).mp (of_decide_eq_true h),
        fun h => decide_eq_true ((hI d (hd.trans ho)).mpr h)⟩)
    simpa only [inside, outside, decide_not] using h
  rw [hword]
  have h := r.formPerm_map_sourceTail a id (by intro _ _ _ _ he; exact he)
  refine ⟨?_, fun d hd => ?_⟩
  · simpa only [id_eq, List.map_id] using h.1
  · simpa only [id_eq, List.map_id] using h.2 d (hd.trans ha.symm)

/-- At a marked terminal, if a side drawing contains exactly the original side darts
after its marker, lifting that entire tail gives the original tail filtered to the side.
The original tail may start from any dart outside the side. -/
theorem HasRegularContacts.separatorSide_tail_eq {G H : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent)
    {A : PolygonalDrawing H} {s : RotationSystem H} (hA : A.Realizes s) (lift : Dart H ↪ Dart G)
    (hlift : ∀ d, (lift d).vertex = d.vertex ∧ A.direction d = D.direction (lift d))
    (m : Dart H) (o : Dart G) (hz : m.vertex = u ∨ m.vertex = v.val) (hm : marked m.vertex)
    (ho : o.vertex = m.vertex) :
    let edges := G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C)
    o.1 ∉ edges →
    (∀ d : Dart G, d.vertex = m.vertex ∧ d.1 ∈ edges ↔
      ∃ x : Dart H, x.vertex = m.vertex ∧ x ≠ m ∧ lift x = d) →
    (s.sourceTail m).map lift = (r.sourceTail o).filter (fun d => decide (d.1 ∈ edges)) := by
  intro edges hoC hcover
  have hmC : (lift m).1 ∉ edges := by
    intro h
    obtain ⟨x, _, hne, he⟩ := (hcover (lift m)).mp ⟨(hlift m).1, h⟩
    exact hne (lift.injective he)
  let f := s.sourceTailEquiv m
  let rank := r.rotationDistance o
  change (List.ofFn fun i => (f.symm i).val).map lift = _
  rw [List.map_ofFn]
  have hleft : (List.ofFn fun i => lift (f.symm i).val).Pairwise (fun a b => rank a < rank b) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have hi := (f.symm i).property
    have hj := (f.symm j).property
    have hiC := ((hcover _).mpr ⟨_, hi.1, hi.2, rfl⟩).2
    have hjC := ((hcover _).mpr ⟨_, hj.1, hj.2, rfl⟩).2
    apply (hD.rotationDistance_lt_iff_of_separatorSide hsimple hR hvertices hG heven hconn
      v hu hv C hA lift hlift m o hz hm ho hmC hoC hi.1 hj.1 hiC hjC).mp
    rw [sourceTail_rank, sourceTail_rank]
    exact Nat.add_lt_add_right hij _
  apply eq_of_pairwise_rank_and_mem hleft
    ((sourceTail_pairwise r o).filter (fun d => decide (d.1 ∈ edges)))
  intro d
  rw [List.mem_filter, List.mem_ofFn', r.mem_sourceTail_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨hd, hdC⟩ := (hcover _).mpr ⟨_, (f.symm i).property.1, (f.symm i).property.2, rfl⟩
    have hne : lift (f.symm i).val ≠ o := fun h => hoC (h ▸ hdC)
    exact ⟨⟨hd.trans ho.symm, hne⟩, hdC⟩
  · rintro ⟨⟨hd, _⟩, hdC⟩
    obtain ⟨x, hx, hne, he⟩ := (hcover _).mp ⟨hd.trans ho, hdC⟩
    exact ⟨f ⟨x, hx, hne⟩, (congrArg (fun d => lift d.val) (f.symm_apply_apply _)).trans he⟩

/-- Concatenating disjoint separator blocks in representative rank order reconstructs
the original clockwise tail restricted to the listed pieces. In particular, the piece
containing the cut dart can be omitted. -/
private theorem HasRegularContacts.separatorPieces_tail_eq {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u z : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (hz : z = u ∨ z = v.val) (hm : marked z)
    {ι : Type*} (pieces : ι → Finset (Fin G.edges.length)) (port : ι → Dart G)
    (hport : ∀ i, (port i).vertex = z ∧ (port i).1 ∈ pieces i)
    (hpieces : ∀ i, pieces i = {(port i).1} ∨ ∃ C :
      (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent,
        pieces i = G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C))
    (o : Dart G) (ho : o.vertex = z) (order : List ι)
    (hsorted : order.Pairwise fun i j => Disjoint (pieces i) (pieces j) ∧
      r.rotationDistance o (port i) < r.rotationDistance o (port j))
    (hout : ∀ i ∈ order, o.1 ∉ pieces i) :
    let tail := r.sourceTail o
    order.flatMap (fun i => tail.filter (fun d => decide (d.1 ∈ pieces i))) =
      tail.filter (fun d => order.any (fun i => decide (d.1 ∈ pieces i))) := by
  intro tail
  let block (i : ι) := tail.filter (fun d => decide (d.1 ∈ pieces i))
  have incident (d : Dart G) (hd : d ∈ tail) : d.vertex = z :=
    ((r.mem_sourceTail_iff o d).mp hd).1.trans ho
  have memBlock (i : ι) (d : Dart G) : d ∈ block i ↔ d ∈ tail ∧ d.1 ∈ pieces i := by
    simp [block]
  have htail := sourceTail_pairwise r o
  have hflat : (order.flatMap block).Pairwise (fun a b =>
      r.rotationDistance o a < r.rotationDistance o b) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => htail.filter _, hsorted.imp_of_mem ?_⟩
    intro i j hi hj hij x hx y hy
    obtain ⟨hx', hxi⟩ := (memBlock i x).mp hx
    obtain ⟨hy', hyj⟩ := (memBlock j y).mp hy
    exact (hD.rotationDistance_lt_iff_of_piece_representatives hsimple hR hvertices
      hG heven hconn v hu hv hz hm pieces port hport hpieces hij.1 o ho (hout i hi) (hout j hj)
        (incident x hx') (incident y hy') hxi hyj).mpr hij.2
  apply eq_of_pairwise_rank_and_mem hflat (htail.filter _)
  intro d
  change d ∈ order.flatMap block ↔ d ∈ tail.filter _
  simp only [List.mem_flatMap, memBlock, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hd, hdi⟩ => ⟨hd, i, hi, hdi⟩,
    fun ⟨hd, i, hi, hdi⟩ => ⟨i, hi, hd, hdi⟩⟩

/-- The finite separator pieces other than a reference piece admit a common list for
gluing. At a marked first terminal the list recovers the clockwise dart blocks, and at
a marked second terminal its reverse recovers them. Reading the reference piece from
an exterior cut completes the cyclic successor at either marked terminal. -/
theorem HasRegularContacts.exists_separatorPiece_order {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (o : ↥(G.separatorPieces u v)) :
    let ι := ↥(G.separatorPieces u v)
    let edges (i : ι) := G.separatorPieceEdges u v i.val
    let block (cut : Dart G) (i : ι) := (r.sourceTail cut).filter (fun d => decide (d.1 ∈ edges i))
    let reads (word : List (Dart G)) (z : ℕ) :=
      word.Nodup ∧ ∀ d : Dart G, d.vertex = z → word.formPerm d = r.rotate d
    ∃ (a b : ι → Dart G) (order : List ι),
      (∀ i, (a i).vertex = u ∧ (b i).vertex = v.val ∧
        (a i).1 ∈ edges i ∧ (b i).1 ∈ edges i) ∧
      order.Nodup ∧ (∀ i, i ∈ order ↔ i ≠ o) ∧
      (marked u → ∀ ext : Dart G, ext.vertex = u → ext.1 ∉ edges o →
        reads (block ext o ++ order.flatMap (block (a o))) u) ∧
      (marked v.val → ∀ ext : Dart G, ext.vertex = v.val → ext.1 ∉ edges o →
        reads (order.reverse.flatMap (block (b o)) ++ block ext o) v.val) := by
  classical
  intro ι edges block reads
  let agrees (cut : Dart G) (order : List ι) :=
    order.flatMap (block cut) = (r.sourceTail cut).filter (fun d => decide (d.1 ∉ edges o))
  have hall (i : ι) := exists_darts_separatorPiece v hG hconn hD.reverse_vertex_ne hu hv
    i.val i.property
  choose a b ha hb haMem hbMem ports using hall
  have disjoint {i j : ι} (hne : i ≠ j) : Disjoint (edges i) (edges j) :=
    disjoint_separatorPieceEdges v hG i.property j.property (fun h => hne (Subtype.ext h))
  have inj (port : ι → Dart G) (hport : ∀ i, (port i).1 ∈ edges i) :
      Function.Injective fun i => (port i).1 := fun i j he => by
    by_contra hne
    change (port i).1 = (port j).1 at he
    exact Finset.disjoint_left.mp (disjoint hne) (hport i) (he.symm ▸ hport j)
  let original : List ι := (Finset.univ.erase o).toList
  have memOriginal (i : ι) : i ∈ original ↔ i ≠ o := by
    simp only [original, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true]
  let sorted (port : ι → Dart G) := original.mergeSort fun i j => decide
    (r.rotationDistance (port o) (port i) ≤ r.rotationDistance (port o) (port j))
  have perm (port : ι → Dart G) : (sorted port).Perm original := List.mergeSort_perm _ _
  have covers (order : List ι) (horder : ∀ i, i ∈ order ↔ i ≠ o) (d : Dart G) :
      order.any (fun i => decide (d.1 ∈ edges i)) = decide (d.1 ∉ edges o) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hd⟩ hdo
      exact Finset.disjoint_left.mp (disjoint ((horder i).mp hi)) hd hdo
    · intro hd
      obtain ⟨p, ⟨hp, hdp⟩, _⟩ := existsUnique_separatorPiece_of_edge v hG d.1
      let i : ι := ⟨p, hp⟩
      exact ⟨i, (horder i).mpr (fun h => hd (h ▸ hdp)), hdp⟩
  have read {z : ℕ} (hz : z = u ∨ z = v.val) (hm : marked z) (port : ι → Dart G)
      (hfiber : ∀ i, (port i).vertex = z) (hmem : ∀ i, (port i).1 ∈ edges i) :
      agrees (port o) (sorted port) := by
    have hpieces (i : ι) : edges i = {(port i).1} ∨ ∃ C,
        edges i = G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C) := by
      rcases i with ⟨C | e, hi⟩
      · exact Or.inr ⟨C, rfl⟩
      · left
        change ({e} : Finset (Fin G.edges.length)) = {(port ⟨.inr e, hi⟩).1}
        rw [Finset.mem_singleton.mp (hmem ⟨.inr e, hi⟩)]
    let rank (i : ι) := r.rotationDistance (port o) (port i)
    have hsort : (sorted port).Pairwise (fun i j => rank i ≤ rank j) :=
      pairwise_mergeSort_by_nat original rank
    have hnodup : (sorted port).Nodup := (perm port).nodup_iff.mpr (Finset.nodup_toList _)
    have hstrict : (sorted port).Pairwise (fun i j => Disjoint (edges i) (edges j) ∧
        rank i < rank j) := by
      apply (hsort.and hnodup).imp
      intro i j hij
      refine ⟨disjoint hij.2, lt_of_le_of_ne hij.1 (fun he => hij.2 (inj port hmem ?_))⟩
      exact congrArg Prod.fst ((r.rotationDistance_eq_iff_eq _ _ _
        ((hfiber o).trans (hfiber i).symm) ((hfiber o).trans (hfiber j).symm)).mp he)
    have inOrder (i : ι) : i ∈ sorted port ↔ i ≠ o :=
      (perm port).mem_iff.trans (memOriginal i)
    have hout (i : ι) (hi : i ∈ sorted port) : (port o).1 ∉ edges i :=
      fun h => Finset.disjoint_left.mp (disjoint ((inOrder i).mp hi)) h (hmem o)
    exact (hD.separatorPieces_tail_eq hsimple hR hvertices hG heven hconn v hu hv hz hm
      edges port (fun i => ⟨hfiber i, hmem i⟩) hpieces (port o) (hfiber o) (sorted port)
      hstrict hout).trans (List.filter_congr fun d _ => covers (sorted port) inOrder d)
  let order := if marked u then sorted a else (sorted b).reverse
  have hp : order.Perm original := by
    by_cases hmark : marked u
    · simpa only [order, ite_eq_left hmark] using perm a
    · simpa only [order, ite_eq_right hmark] using (List.reverse_perm _).trans (perm b)
  have forward : marked u → agrees (a o) order := by
    intro hmark
    simpa only [order, ite_eq_left hmark] using read (Or.inl rfl) hmark a ha haMem
  have backward : marked v.val → agrees (b o) order.reverse := by
    intro hmark
    suffices hr : order.reverse = sorted b by
      rw [hr]
      exact read (Or.inr rfl) hmark b hb hbMem
    by_cases hmarkU : marked u
    · let component (i : ι) := i.val.elim some (fun _ => none)
      have hcomponents ⦃i j : ι⦄ ⦃C⦄ (hi : component i = some C) (hj : component j = some C) :
          i = j := by
        have underlying {k : ι} (hk : component k = some C) : k.val = .inl C := by
          rcases k with ⟨c | e, _⟩
          · exact congrArg Sum.inl (Option.some.inj hk)
          · cases hk
        exact Subtype.ext ((underlying hi).trans (underlying hj).symm)
      have hports (i : ι) : match component i with
        | none => b i = (a i).reverse
        | some C => (a i).reverse.vertex ∈ Subtype.val '' C.supp ∧
            (b i).reverse.vertex ∈ Subtype.val '' C.supp := by
        rcases i with ⟨c | e, hi⟩
        · exact ports ⟨.inl c, hi⟩
        · exact ports ⟨.inr e, hi⟩
      simpa only [order, ite_eq_left hmarkU] using
        (hD.mergeSort_eq_reverse_of_separating_components hsimple hR hG heven
          (u := u) (v := v.val) v.property.symm hmarkU hmark a b ha hb (inj a haMem)
          component hcomponents (fun k => by
            cases hc : component k <;> simpa only [hc] using hports k) o original
          (fun h => (memOriginal o).mp h rfl)).symm
    · simp [order, hmarkU]
  refine ⟨a, b, order, fun i => ⟨ha i, hb i, haMem i, hbMem i⟩,
    hp.nodup_iff.mpr (Finset.nodup_toList _), fun i => hp.mem_iff.trans (memOriginal i), ?_, ?_⟩
  · intro hmark ext hext hout
    have h := hD.formPerm_separatorPiece_eq hsimple hR hvertices hG heven hconn
      v hu hv (Or.inl rfl) hmark o.val ext (a o) hext (ha o) hout (haMem o)
    change reads (block ext o ++ (r.sourceTail (a o)).filter
      (fun d => decide (d.1 ∉ edges o))) u at h
    have hf := forward hmark
    change order.flatMap (block (a o)) = _ at hf
    rw [hf]
    exact h
  · intro hmark ext hext hout
    have h := hD.formPerm_separatorPiece_eq hsimple hR hvertices hG heven hconn
      v hu hv (Or.inr rfl) hmark o.val ext (b o) hext (hb o) hout (hbMem o)
    let rest := order.reverse.flatMap (block (b o))
    have specification : reads (block ext o ++ rest) v.val := by
      rw [show rest = _ from backward hmark]
      exact h
    have rotated : (rest ++ block ext o).IsRotated (block ext o ++ rest) :=
      List.isRotated_append
    have hn := rotated.nodup_iff.mpr specification.1
    exact ⟨hn, fun d hd => by
      change (rest ++ block ext o).formPerm d = _
      rw [List.formPerm_eq_of_isRotated hn rotated]
      exact specification.2 d hd⟩

end Cslib.Complexity.Graph.PolygonalDrawing
