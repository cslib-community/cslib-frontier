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
import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ComponentOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation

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
  have sorted (rank : ι → ℕ) : (order rank).Pairwise (fun i j => rank i ≤ rank j) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun i j => decide (rank i ≤ rank j))
      (fun _ _ _ => by simpa only [decide_eq_true_eq] using le_trans)
      (fun i j => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total _ _) pieces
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

end Cslib.Complexity.Graph.PolygonalDrawing
