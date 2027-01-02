/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceRealization
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation

/-!
# Graphs with hubs

A *hub* is an auxiliary vertex with arcs from and to the given vertices only. An arc from `i` to `j`
can be replaced by a way through a hub. This file says when a graph with hubs has given shortest
distances between the other vertices.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.hubGraph`: a graph with hubs, and no arcs between them.

## Main results

* `isDistanceRealization_hubGraph_iff`: eliminating the hubs replaces the arcs by the smallest of
  their weights and the (min,+) product of the weights into and out of the hubs.
* `IsShortestDistanceMatrix.isDistanceRealization_hubGraph`: if no way through a single hub is
  shorter than the distance between its ends, then all arcs that are covered by a way through a hub
  may be removed together. Nothing needs to be checked about ways through several hubs, about cycles
  or about the order of the removals. Both conditions on the new arcs are also necessary, because
  the shortest distances in `isDistanceRealization_hubGraph_iff` lie below the weights.
* `ncard_hubGraph`: the number of arcs.

With one arc for each way through a hub, the number of arcs can only drop if some hub is on shortest
paths for more pairs than it has arcs. For Boolean matrices, Nechiporuk's theorem says that this
needs two rows and two columns with four entries `true`. An example shows that the corresponding
statement for weights is wrong: one hub can save an arc although no two sources and two sinks
satisfy `M i j + M k l = M i l + M k j`. There, the pairs of sources and sinks with a shortest path
through the hub form a graph without cycles of length four, but with more edges than vertices.

If the vertices of `hubGraph` are only sources and sinks, then this is a factorization of a matrix
over the (min,+) semiring; see `CslibFrontier.Algorithms.Lean.Assignment.TropicalRankRealization`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V K G : Type*}

/-- The graph with the arcs `A` on `V`, and for each hub `k : K` an arc of weight `X i k` from `i`
to `k` and one of weight `Y k j` from `k` to `j`. There are no arcs between hubs. -/
@[expose] def hubGraph (A : V → V → WithTop G) (X : V → K → WithTop G) (Y : K → V → WithTop G) :
    V ⊕ K → V ⊕ K → WithTop G
  | .inl i, .inl j => A i j
  | .inl i, .inr k => X i k
  | .inr k, .inl j => Y k j
  | .inr _, .inr _ => ⊤

/-- The arcs of a graph with hubs. -/
theorem ncard_hubGraph [Finite V] [Finite K] (A : V → V → WithTop G) (X : V → K → WithTop G)
    (Y : K → V → WithTop G) : {e : (V ⊕ K) × (V ⊕ K) | hubGraph A X Y e.1 e.2 ≠ ⊤}.ncard =
      {e : V × V | A e.1 e.2 ≠ ⊤}.ncard + {e : V × K | X e.1 e.2 ≠ ⊤}.ncard +
        {e : K × V | Y e.1 e.2 ≠ ⊤}.ncard := by
  have h : {e : (V ⊕ K) × (V ⊕ K) | hubGraph A X Y e.1 e.2 ≠ ⊤} =
      Prod.map .inl .inl '' {e : V × V | A e.1 e.2 ≠ ⊤} ∪
        Prod.map .inl .inr '' {e : V × K | X e.1 e.2 ≠ ⊤} ∪
          Prod.map .inr .inl '' {e : K × V | Y e.1 e.2 ≠ ⊤} := by
    ext ⟨_ | _, _ | _⟩ <;> simp [hubGraph]
  rw [h, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ (Sum.inl_injective.prodMap Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sum.inl_injective.prodMap Sum.inr_injective),
    Set.ncard_image_of_injective _ (Sum.inr_injective.prodMap Sum.inl_injective)]
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨_ | _, _ | _⟩ <;> simp

variable [AddCommMonoid G] [LinearOrder G]

/-- Some walk from `x` to `y` has at most the weight `c`, unless `c` is infinite. -/
private def HasWalkLE (D : V → V → WithTop G) (x y : V) (c : WithTop G) : Prop :=
  ∀ w : G, c ≤ w → ∃ p, (distanceGraph D).IsWalk (fun _ => True) x y p ∧
    (distanceGraph D).walkWeight p ≤ w

private theorem HasWalkLE.mono {D : V → V → WithTop G} {x y : V} {b c : WithTop G}
    (h : HasWalkLE D x y b) (hbc : b ≤ c) : HasWalkLE D x y c :=
  fun w hw => h w (hbc.trans hw)

private theorem hasWalkLE_self (D : V → V → WithTop G) (x : V) : HasWalkLE D x x 0 :=
  fun _ hw => ⟨[], rfl, by exact_mod_cast hw⟩

private theorem hasWalkLE_arc (D : V → V → WithTop G) (x y : V) : HasWalkLE D x y (D x y) :=
  fun _ hw => ⟨[⟨(x, y), ne_top_of_le_ne_top WithTop.coe_ne_top hw⟩], ⟨rfl, trivial, rfl⟩, by
    simpa [distanceGraph, WithTop.untop_le_iff] using hw⟩

private theorem HasWalkLE.inf [Fintype V] {D : K → K → WithTop G} {x y : K} {f : V → WithTop G}
    (h : ∀ u, HasWalkLE D x y (f u)) : HasWalkLE D x y (Finset.univ.inf f) := fun w hw => by
  obtain ⟨u, -, hu⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top w)).mp hw
  exact h u w hu

variable [IsOrderedAddMonoid G]

private theorem HasWalkLE.add {D : V → V → WithTop G} {x y z : V} {b c : WithTop G}
    (h₁ : HasWalkLE D x y b) (h₂ : HasWalkLE D y z c) : HasWalkLE D x z (b + c) := fun w hw => by
  cases b with
  | top => simp at hw
  | coe b =>
    cases c with
    | top => simp at hw
    | coe c =>
      obtain ⟨p, hp, hpb⟩ := h₁ b le_rfl
      obtain ⟨q, hq, hqc⟩ := h₂ c le_rfl
      refine ⟨p ++ q, hp.append hq, ?_⟩
      rw [ArcGraph.walkWeight_append]
      exact (add_le_add hpb hqc).trans (by exact_mod_cast hw)

private theorem isShortestDistanceMatrix_of_hasWalkLE {D d : V → V → WithTop G}
    (hd : IsDistanceMatrix d) (le : ∀ i j, d i j ≤ D i j)
    (h : ∀ i j, HasWalkLE D i j (d i j)) : IsShortestDistanceMatrix D d := by
  refine ⟨hd, le, fun i j w hw => ?_⟩
  obtain ⟨p, hp, hpw⟩ := h i j w hw.le
  exact ⟨p, hp, hpw.antisymm (by exact_mod_cast hw.symm.trans_le (hd.le_walkWeight le hp))⟩

omit [IsOrderedAddMonoid G] in
private theorem le_inf_add [Fintype V] {a c : WithTop G} {f : V → WithTop G}
    (h : ∀ u, a ≤ f u + c) : a ≤ Finset.univ.inf f + c := by
  rcases (Finset.univ : Finset V).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  · obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf _ h0 f
    exact hu ▸ h u

omit [IsOrderedAddMonoid G] in
private theorem le_inf_add_inf [Fintype V] {a : WithTop G} {f g : V → WithTop G}
    (h : ∀ u v, a ≤ f u + g v) : a ≤ Finset.univ.inf f + Finset.univ.inf g :=
  le_inf_add fun u => add_comm (f u) _ ▸ le_inf_add fun v => add_comm (f u) _ ▸ h u v

variable {A D d : V → V → WithTop G} {X : V → K → WithTop G} {Y : K → V → WithTop G}

/-- If every arc of `D` remains or is replaced by a way through a hub, then every walk of `D` has a
counterpart in the graph with hubs. -/
private theorem hasWalkLE_hubGraph (hd : IsShortestDistanceMatrix D d)
    (hD : ∀ i j, A i j ≤ D i j ∨ ∃ k, X i k + Y k j ≤ D i j) (i j : V) :
    HasWalkLE (hubGraph A X Y) (.inl i) (.inl j) (d i j) := fun w hw => by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hw)
  obtain ⟨p, hp, rfl⟩ := hd.walk i j v hv.symm
  rw [← hv] at hw
  have arc := hasWalkLE_arc (hubGraph A X Y)
  refine HasWalkLE.mono ?_ hw w le_rfl
  clear hv hw
  induction p generalizing i with
  | nil =>
    obtain rfl : i = j := hp
    exact hasWalkLE_self _ _
  | cons a p ih =>
    obtain ⟨rfl, -, hp⟩ := hp
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    refine HasWalkLE.add ?_ (ih _ hp)
    rcases hD a.val.1 a.val.2 with h | ⟨k, h⟩
    · exact (arc (.inl _) (.inl _)).mono h
    · exact ((arc (.inl _) (.inr k)).add (arc (.inr k) (.inl _))).mono h

/-- **Compression by hubs**: let `d` hold the shortest distances of `D`. Add hubs such that no way
through one of them is shorter than the distance between its ends, for all pairs of vertices. Then
every arc of `D` for which some way through a hub is no longer may be removed, all of them at the
same time. -/
theorem IsShortestDistanceMatrix.isDistanceRealization_hubGraph [Finite V]
    (hd : IsShortestDistanceMatrix D d) (hXY : ∀ i k j, d i j ≤ X i k + Y k j)
    (hA : ∀ i j, d i j ≤ A i j) (hD : ∀ i j, A i j ≤ D i j ∨ ∃ k, X i k + Y k j ≤ D i j) :
    IsDistanceRealization (hubGraph A X Y) Sum.inl d := by
  classical
  have := Fintype.ofFinite V
  -- The distances from any vertex to `V`, and those from `V` to any vertex.
  let C : V ⊕ K → V → WithTop G :=
    Sum.elim d fun k u => Finset.univ.inf fun v => Y k v + d v u
  let R : V → V ⊕ K → WithTop G := fun u =>
    Sum.elim (d u) fun k => Finset.univ.inf fun v => d u v + X v k
  have hC (x u v) : C x v ≤ C x u + d u v := by
    rcases x with i | k
    · exact hd.tri i v u
    · refine le_inf_add fun a => (Finset.inf_le (Finset.mem_univ a)).trans ?_
      rw [add_assoc]
      exact add_le_add_right (hd.tri a v u) _
  have hRC (y u v) : d u v ≤ R u y + C y v := by
    rcases y with j | k
    · exact hd.tri u v j
    · refine le_inf_add_inf fun a b => (hd.le_add_add (hXY a k b) u v).trans_eq ?_
      ac_rfl
  have hCR (x u) : 0 ≤ C x u + R u x := by
    rcases x with i | k
    · exact (hd.self i).symm.trans_le (hd.tri i i u)
    · refine le_inf_add_inf fun a b => ?_
      calc 0 = d a a := (hd.self a).symm
        _ ≤ d a u + d u b + d b a := (hd.tri a a b).trans (add_le_add_left (hd.tri a b u) _)
        _ ≤ d a u + d u b + (X b k + Y k a) := add_le_add_right (hXY b k a) _
        _ = _ := by ac_rfl
  let e (x y : V ⊕ K) : WithTop G := if x = y then 0 else Finset.univ.inf fun u => C x u + R u y
  have he (x y u) : e x y ≤ C x u + R u y := by
    obtain rfl | h := eq_or_ne x y
    · simpa [e] using hCR x u
    · simpa [e, h] using Finset.inf_le (f := fun u => C x u + R u y) (Finset.mem_univ u)
  have hed (i j) : e (.inl i) (.inl j) = d i j := by
    refine le_antisymm ((he _ _ i).trans_eq (by simp [C, R, hd.self])) ?_
    by_cases h : i = j
    · simp [e, h, hd.self]
    · simpa [e, h, C, R] using fun u => hd.tri i j u
  refine ⟨e, isShortestDistanceMatrix_of_hasWalkLE ⟨fun x => by simp [e], fun x y z => ?_⟩
    (fun x y => ?_) fun x y => ?_, hed⟩
  · by_cases hxz : x = z
    · simp [e, hxz]
    by_cases hzy : z = y
    · simp [e, hzy]
    rw [show e x z = _ from ite_eq_right hxz, show e z y = _ from ite_eq_right hzy]
    refine le_inf_add_inf fun u v => (he x y v).trans ?_
    calc C x v + R v y ≤ C x u + d u v + R v y := add_le_add_left (hC x u v) _
      _ ≤ C x u + (R u z + C z v) + R v y := add_le_add_left (add_le_add_right (hRC z u v) _) _
      _ = _ := by ac_rfl
  · rcases x with i | k <;> rcases y with j | l
    · exact (hed i j).trans_le (hA i j)
    · refine (he _ _ i).trans ((add_le_add_right (Finset.inf_le (Finset.mem_univ i)) _).trans_eq ?_)
      simp [C, hubGraph, hd.self]
    · refine (he _ _ j).trans ((add_le_add_left (Finset.inf_le (Finset.mem_univ j)) _).trans_eq ?_)
      simp [R, hubGraph, hd.self]
    · exact le_top
  · have arc := hasWalkLE_arc (hubGraph A X Y)
    have old := hasWalkLE_hubGraph hd hD
    obtain rfl | h := eq_or_ne x y
    · simpa [e] using hasWalkLE_self _ x
    rw [show e x y = _ from ite_eq_right h]
    refine .inf fun u => HasWalkLE.add (y := .inl u) ?_ ?_
    · rcases x with i | k
      · exact old i u
      · exact .inf fun v => (arc (.inr k) (.inl v)).add (old v u)
    · rcases y with j | k
      · exact old u j
      · exact .inf fun v => (old u v).add (arc (.inl v) (.inr k))

/-- **Hubs replace arcs by sums**: a graph with hubs realizes the distances `d` on `V` if and only
if `d` holds the shortest distances of the graph on `V` whose weights are the smallest of those of
`A` and the (min,+) product of `X` and `Y`. -/
theorem isDistanceRealization_hubGraph_iff [Finite V] [Fintype K] :
    IsDistanceRealization (hubGraph A X Y) Sum.inl d ↔
      IsShortestDistanceMatrix
        (fun i j => min (A i j) (Finset.univ.inf fun k => X i k + Y k j)) d := by
  let B : V → V → WithTop G := fun i j => min (A i j) (Finset.univ.inf fun k => X i k + Y k j)
  change _ ↔ IsShortestDistanceMatrix B d
  constructor
  · intro h
    have hd := h.isDistanceMatrix
    obtain ⟨e, he, hed⟩ := h
    refine isShortestDistanceMatrix_of_hasWalkLE hd (fun i j => le_min ?_ ?_) fun i j w hw => ?_
    · exact (hed i j).symm.trans_le (he.le (.inl i) (.inl j))
    · refine Finset.le_inf fun k _ => (hed i j).symm.trans_le ?_
      exact (he.tri _ _ (.inr k)).trans (add_le_add (he.le _ _) (he.le _ _))
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hw)
      obtain ⟨p, hp, rfl⟩ := he.walk (.inl i) (.inl j) v ((hed i j).trans hv.symm)
      rw [← hv] at hw
      refine HasWalkLE.mono (D := B) ?_ hw w le_rfl
      -- A walk that starts at a hub is continued backwards by an arc into the hub.
      suffices ∀ (p) (x : V ⊕ K), (distanceGraph (hubGraph A X Y)).IsWalk (fun _ => True) x
          (.inl j) p → x.elim
            (fun i => HasWalkLE B i j ((distanceGraph (hubGraph A X Y)).walkWeight p : G))
            fun k => ∀ i, HasWalkLE B i j
              (X i k + ((distanceGraph (hubGraph A X Y)).walkWeight p : G)) from this p _ hp
      intro p
      induction p with
      | nil =>
        rintro x rfl
        exact hasWalkLE_self _ _
      | cons a p ih =>
        rintro x ⟨rfl, -, hp⟩
        have ih := ih _ hp
        rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
        obtain ⟨⟨u | k, v | l⟩, ha⟩ := a
        · exact ((hasWalkLE_arc _ u v).mono (min_le_left _ _)).add ih
        · exact ih u
        · intro i
          rw [← add_assoc]
          exact ((hasWalkLE_arc _ i v).mono (min_le_of_right_le
            (Finset.inf_le (Finset.mem_univ k)))).add ih
        · exact absurd rfl ha
  · intro h
    refine h.isDistanceRealization_hubGraph (fun i k j => ?_)
      (fun i j => (h.le i j).trans (min_le_left _ _)) fun i j => ?_
    · exact (h.le i j).trans (min_le_of_right_le (Finset.inf_le (Finset.mem_univ k)))
    · by_cases hA : A i j ≤ Finset.univ.inf fun k => X i k + Y k j
      · exact .inl (le_min le_rfl hA)
      · obtain ⟨k, -, hk⟩ := (Finset.inf_le_iff ((not_le.mp hA).trans_le le_top)).mp le_rfl
        exact .inr ⟨k, le_min (hk.trans (not_le.mp hA).le) hk⟩

/-! ### Example -/

section Example

/-- Sixteen distances between four sources and four sinks. -/
private def thetaBlock : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, 0, 0, -2], ![0, -1, -2, 0], ![-2, 0, -3, 0], ![-1, -3, 0, 0]]

/-- No two sources and two sinks have `M i j + M k l = M i l + M k j`. -/
private example : ∀ i k j l, i < k → j < l →
    thetaBlock i j + thetaBlock k l ≠ thetaBlock i l + thetaBlock k j := by decide

/-- Still, one hub saves an arc: it replaces the nine arcs of weight `0` by eight. -/
private example : ∃ H : (Fin 4 ⊕ Fin 4) ⊕ Fin 1 → (Fin 4 ⊕ Fin 4) ⊕ Fin 1 → WithTop ℤ,
    IsDistanceRealization H Sum.inl (zeroDiag (blockGraph thetaBlock)) ∧
      {e : _ × _ | H e.1 e.2 ≠ ⊤}.ncard = 15 := by
  refine ⟨hubGraph (blockGraph fun i j => if thetaBlock i j = 0 then ⊤ else thetaBlock i j)
    (fun i _ => i.elim (fun _ => 0) fun _ => ⊤) (fun _ j => j.elim (fun _ => ⊤) fun _ => 0),
    (isShortestDistanceMatrix_blockGraph _).isDistanceRealization_hubGraph ?_ ?_ ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [ncard_hubGraph, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
      Set.ncard_eq_toFinset_card']
    decide

end Example

end Cslib.Algorithms.ShortestPaths
