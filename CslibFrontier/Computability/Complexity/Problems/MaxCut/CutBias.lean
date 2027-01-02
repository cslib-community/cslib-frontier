/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Tier
import CslibFrontier.Computability.Complexity.Problems.MaxCut.Bias
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Connecting bias circuits to the main graph

A bias circuit computes the opposite of its desired receiver color.
A unit edge to the circuit's designated row then supplies the weak vote.
All circuit rows have higher weights than all the links to receivers.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- A link from a computed bias driver to a vertex in the main graph. -/
structure BiasLink where
  /-- The bias circuit output vertex. -/
  driver : ℕ
  /-- The main-graph vertex to bias. -/
  receiver : ℕ

/-- One priority tier of bias circuits and receiver links. -/
structure BiasLayer where
  /-- Address of the first NOR row; subsequent rows are consecutive. -/
  base : ℕ
  /-- Absolute addresses of the two predecessors of each NOR row. -/
  rows : List (ℕ × ℕ)
  /-- Weak bias links in emission order, allowing multiple links to a receiver. -/
  links : List BiasLink

open Turing.MultiTapeTM

/-- A link encodes the binary driver followed by the binary receiver. -/
enc_structure encBiasLink : BiasLink where
  driver : encNat, receiver : encNat

/-- A layer encodes the binary base, framed binary predecessor pairs, and framed links. -/
enc_structure encBiasLayer : BiasLayer where
  base : encNat, rows : (encList (encProd encNat encNat)), links : (encList encBiasLink)

/-- The weak output links of a bias layer. -/
def BiasLayer.linkEdges (layer : BiasLayer) : List WeightedEdge :=
  layer.links.map fun link => ⟨link.driver, link.receiver, 1⟩

/-- Each NOR row has enough margin to tolerate all output links of this
layer. All rows also share the layer's outer priority scale. -/
def BiasLayer.edges (layer : BiasLayer) : List WeightedEdge :=
  norNetworkEdges 1 (layer.links.length + 1) layer.base layer.rows ++ layer.linkEdges

open ComputableInPolyTime in
/-- Emit the NOR rows at their shared margin and append all unit links in order. -/
theorem BiasLayer.edges_polyTime {α : Type} {enc : α ↪ List Bool} {layer : α → BiasLayer}
    (hl : ComputableInPolyTime layer enc encBiasLayer) :
    ComputableInPolyTime (fun x => (layer x).edges) enc (encList encWeightedEdge) := by
  have hlinks := encBiasLayer_links_polyTime hl
  have hmargin := binary_add' (unary_to_binary.comp (length_list' hlinks)) (const 1)
  have hrows := norNetworkEdges_polyTime (const 1) hmargin
    (encBiasLayer_base_polyTime hl) (encBiasLayer_rows_polyTime hl)
  have h : ComputableInPolyTime (fun x : BiasLink => WeightedEdge.mk x.driver x.receiver 1)
      encBiasLink encWeightedEdge :=
    encWeightedEdge_mk_polyTime (encBiasLink_driver_polyTime id')
      (encBiasLink_receiver_polyTime id') (const 1)
  have hout := (map h).comp hlinks
  exact (listAppend encWeightedEdge).comp (hrows.prod hout)

open ComputableInPolyTime in
/-- The address after the last NOR row is the base plus the row count.
This does not check whether that address is used by any other part of the graph. -/
theorem BiasLayer.nextBase_polyTime {α : Type} {enc : α ↪ List Bool} {layer : α → BiasLayer}
    (hl : ComputableInPolyTime layer enc encBiasLayer) :
    ComputableInPolyTime (fun x => (layer x).base + (layer x).rows.length) enc encNat :=
  binary_add' (encBiasLayer_base_polyTime hl)
    (unary_to_binary.comp (length_list' (encBiasLayer_rows_polyTime hl)))

/-- All endpoints of an ordered bias layer are below its next row address
if every link driver and receiver is also below that address. -/
theorem BiasLayer.endpoints_lt (layer : BiasLayer)
    (horder : ∀ i left right, layer.rows[i]? = some (left, right) →
      left < layer.base + i ∧ right < layer.base + i)
    (hlinks : ∀ link ∈ layer.links,
      link.driver < layer.base + layer.rows.length ∧ link.receiver < layer.base + layer.rows.length)
    {v : ℕ} (hv : v ∈ endpoints layer.edges) :
    v < layer.base + layer.rows.length := by
  change v ∈ (norNetworkEdges 1 (layer.links.length + 1) layer.base layer.rows ++
    layer.linkEdges).flatMap (fun e => [e.u, e.v]) at hv
  rw [List.flatMap_append, List.mem_append] at hv
  rcases hv with hv | hv
  · have href : 1 < layer.base + layer.rows.length := by
      cases hrows : layer.rows with
      | nil =>
        rw [norNetworkEdges_eq_flatMap_zipIdx] at hv
        simp_all only [List.zipIdx_nil, List.flatMap_nil, List.not_mem_nil]
      | cons row rows =>
        have hfirst := horder 0 row.1 row.2 (by rw [hrows]; cases row; rfl)
        simp only [List.length_cons, Nat.add_zero] at hfirst ⊢
        omega
    exact norNetworkEdges_endpoints_lt href horder hv
  · obtain ⟨edge, he, hEnd⟩ := List.mem_flatMap.mp hv
    obtain ⟨link, hlink, rfl⟩ := List.mem_map.mp he
    obtain ⟨hd, hr⟩ := hlinks link hlink
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hEnd
    rcases hEnd with rfl | rfl
    · exact hd
    · exact hr

/-- The assigned colors satisfy every row of the bias layer. -/
@[expose] def BiasLayer.Evaluates (layer : BiasLayer) (side : ℕ → Bool) : Prop :=
  ∀ i left right, layer.rows[i]? = some (left, right) →
    side (layer.base + i) = !(side left || side right)

/-- A link gives a receiver a vote for the specified preferred color. -/
@[expose] def BiasLayer.Prefers (layer : BiasLayer) (side : ℕ → Bool)
    (receiver : ℕ) (preferred : Bool) : Prop :=
  ∃ driver, BiasLink.mk driver receiver ∈ layer.links ∧ side driver = !preferred

private theorem BiasLayer.linkEdges_weight (layer : BiasLayer) :
    (layer.linkEdges.map WeightedEdge.weight).sum = layer.links.length := by
  unfold linkEdges
  induction layer.links with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_comm]

/-- Stability at the row vertices forces all NOR computations even with a weaker tail.
If the first row is itself the true reference (at address 1), its two predecessors
must both be 0, so the input votes still agree even though the reference edge is a loop. -/
theorem BiasLayer.eval_of_stable (layer : BiasLayer) (tail : List WeightedEdge) (side : ℕ → Bool)
    (hone : side 1 = true)
    (horder : ∀ i left right, layer.rows[i]? = some (left, right) →
      left < layer.base + i ∧ right < layer.base + i)
    (hstable : ∀ i < layer.rows.length,
      vertexGain (pushTier layer.edges tail) side (layer.base + i) ≤ 0) :
      layer.Evaluates side := by
  intro i left right hi
  have hbase : 1 ≤ layer.base := by
    cases hrows : layer.rows with
    | nil => simp [hrows] at hi
    | cons row rows =>
      have hfirst := horder 0 row.1 row.2 (by rw [hrows]; cases row; rfl)
      omega
  have hsame (a b : ℕ) (hrow : layer.rows[0]? = some (a, b))
      (href : 1 = layer.base) : side a = side b := by
    have hh := horder 0 a b hrow
    exact congrArg side (show a = b by omega)
  refine norNetworkEdges_spec (margin := layer.links.length + 1) (F := layer.linkEdges)
    hone hbase horder hsame ?_ i left right hi
  intro j hj
  refine ⟨?_, vertexGain_nonpos_of_pushTier (hstable j hj)⟩
  have hh := (vertexGain_bounds layer.linkEdges side (layer.base + j)).1
  rw [layer.linkEdges_weight] at hh
  simp only [Int.natCast_add, Int.natCast_one]
  omega

private example :
    let layer : BiasLayer := ⟨1, [(0, 0)], []⟩
    layer.Evaluates (fun v => v == 1) ∧
      ∀ v ∈ endpoints layer.edges, v < 2 := by
  let layer : BiasLayer := ⟨1, [(0, 0)], []⟩
  have horder (i left right : ℕ) (h : layer.rows[i]? = some (left, right)) :
      left < layer.base + i ∧ right < layer.base + i := by
    cases i with
    | zero =>
      change some (0, 0) = some (left, right) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      decide
    | succ i => simp [layer] at h
  refine ⟨layer.eval_of_stable [] _ rfl horder ?_, fun v hv => ?_⟩
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    rw [pushTier_nil, BiasLayer.edges, norNetworkEdges_eq_flatMap_zipIdx]
    change vertexGain [⟨1, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩] (fun v => v == 1) 1 ≤ 0
    decide
  · exact layer.endpoints_lt horder (by simp [layer]) hv

private theorem sum_linkVotes (links : List BiasLink) (side : ℕ → Bool) (target : BiasLink)
    (hn : (links.map BiasLink.receiver).Nodup) (hm : target ∈ links)
    (hd : ∀ link ∈ links, link.driver ≠ target.receiver) :
    (links.map fun link => edgeVote side target.receiver ⟨link.driver, link.receiver, 1⟩).sum =
      vote (side target.receiver) (side target.driver) 1 := by
  induction links with
  | nil => cases hm
  | cons first rest ih =>
    have hn' := List.nodup_cons.mp hn
    have hf := hd first (List.mem_cons_self)
    have ht (link : BiasLink) (h : link ∈ rest) := hd link (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with heq | hrest
    · subst first
      have hz (link : BiasLink) (h : link ∈ rest) :
          edgeVote side target.receiver ⟨link.driver, link.receiver, 1⟩ = 0 := by
        have hn₀ : link.receiver ≠ target.receiver := fun hsame =>
          hn'.1 (List.mem_map.mpr ⟨link, h, hsame⟩)
        simp [edgeVote, ht _ h, hn₀]
      rw [List.map_congr_left hz]
      simp [edgeVote, hf]
    · have hd' : first.receiver ≠ target.receiver := fun heq =>
        hn'.1 (List.mem_map.mpr ⟨target, hrest, heq.symm⟩)
      rw [ih hn'.2 hrest ht]
      simp [edgeVote, hf, hd']

/-- If the receiver links are unique and drivers are private to the layer,
an evaluated preferred color contributes exactly its one signed vote in
the link slice. -/
theorem BiasLayer.linkGain (layer : BiasLayer) (side : ℕ → Bool) {v : ℕ} {pref : Bool}
    (huniq : (layer.links.map BiasLink.receiver).Nodup)
    (hv : v < layer.base) (hdrivers : ∀ l ∈ layer.links, layer.base ≤ l.driver)
    (h : layer.Prefers side v pref) :
    vertexGain layer.linkEdges side v = vote (side v) (!pref) 1 := by
  obtain ⟨driver, hm, hdriver⟩ := h
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp only [linkEdges, List.map_map]
  change (layer.links.map fun link => edgeVote side v ⟨link.driver, link.receiver, 1⟩).sum =
    vote (side v) (!pref) 1
  have hh := sum_linkVotes layer.links side ⟨driver, v⟩ huniq hm fun l hl => by
    have := hdrivers l hl
    dsimp only
    omega
  simpa only [hdriver] using hh

/-- Below the bias rows, a receiver not read by the network sees only the
unit links. -/
theorem BiasLayer.gain_eq_linkGain (layer : BiasLayer) (side : ℕ → Bool) {v : ℕ}
    (href : v ≠ 1) (hv : v < layer.base)
    (hrows : ∀ row ∈ layer.rows, v ≠ row.1 ∧ v ≠ row.2) :
    vertexGain layer.edges side v = vertexGain layer.linkEdges side v := by
  have hnet := not_mem_endpoints_norNetworkEdges (margin := layer.links.length + 1)
    href hv hrows
  rw [edges, vertexGain_append, vertexGain_eq_zero_of_not_mem_endpoints hnet side, zero_add]

/-- A vertex below the layer has no link gain if it is not a receiver. -/
theorem BiasLayer.linkGain_eq_zero (layer : BiasLayer) (side : ℕ → Bool) {v : ℕ}
    (hv : v < layer.base) (hdrivers : ∀ link ∈ layer.links, layer.base ≤ link.driver)
    (hrecv : ∀ link ∈ layer.links, v ≠ link.receiver) :
    vertexGain layer.linkEdges side v = 0 := by
  refine vertexGain_eq_zero_of_not_mem_endpoints (fun hm => ?_) side
  change v ∈ (layer.links.map
    (fun link => (⟨link.driver, link.receiver, 1⟩ : WeightedEdge))).flatMap
      (fun e => [e.u, e.v]) at hm
  obtain ⟨_, he, hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨link, hlink, rfl⟩ := List.mem_map.mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with he | he
  · exact (not_lt_of_ge (he.symm ▸ hdrivers link hlink)) hv
  · exact hrecv link hlink he

end Cslib.Complexity.MaxCut
